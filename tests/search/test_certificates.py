"""Certificates of a search checked again in Lean (loop.recheck), and certificates made to fool that check.

The claims use Lean core only, on the built project of `src/refuto/examples/minimal`."""
import json
import shutil
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path

import pytest

from conftest import STAGE0_ELAN, built_minimal
from refuto import cli
from refuto.cli import audit as audit_cli
from refuto.kernel import archived, render, runinfo
from refuto.kernel.lean import Lean
from refuto.kernel.project import open_project
from refuto.kernel.targets import Signature, Target, TargetSet, oracle
from refuto.search import loop

CLAIMS: str = """-- fuzz-upstream: minimal
import Minimal.Challenge
namespace Claims
theorem small (n : Nat) : n < 2 := sorry
theorem constrained (n : Nat) (hn : 2 ≤ n) : n = 2 := sorry
theorem poly.{u} (α : Type u) (a b : α) : a = b := sorry
theorem short (l : List Nat) : l.length < 1 := sorry
theorem fixes_zero (f : Nat → Nat) : f 0 = 0 := sorry
def data : Fin 0 := sorry
end Claims
"""


@dataclass(frozen=True)
class Searched:
    ts: TargetSet
    lean: Lean
    run_dir: Path
    sigs: dict[str, Signature]

    def target(self, name: str) -> Target:
        [target] = [t for t in self.ts.targets if t.id == f"Claims/{name}"]
        return target

    def finding(self, name: str) -> tuple[str, list[tuple[str, str]], str]:
        """The key, assignment and certificate of the first finding on the claim `name`."""
        row = next(row for row in loop.recorded_findings(self.run_dir) if row[0] == f"Claims/{name}")
        return (row[1], [(binder, key) for binder, key in json.loads(row[5])],
                (self.run_dir / "findings" / f"{row[1]}.lean").read_text())

    def check(self, name: str, certificate: str, *, same_version: bool = True) -> loop.CertificateCheck:
        """The check of `certificate` in the place of the first finding on `name`."""
        key, assignment, _ = self.finding(name)
        target = self.target(name)
        return loop.verify_certificate(self.lean, None, self.ts, target, key, certificate,
                                       signature=self.sigs[target.const], assignment=assignment,
                                       same_version=same_version)

    def with_code(self, name: str, code: str) -> str:
        """The first certificate of `name` with `code` run after its candidate."""
        key, _, certificate = self.finding(name)
        head, report, tail = certificate.rpartition(f"\n#print axioms {render.candidate_name(key)}\n")
        assert report
        return f"{head}\nopen Lean Elab Command in\nrun_cmd do\n{code}{report}{tail}"


@pytest.fixture(scope="module")
def searched(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Searched]:
    work = tmp_path_factory.mktemp("certificates")
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("ELAN_HOME", str(STAGE0_ELAN))
        lean = Lean(open_project(built_minimal(work) / "minimal", elan=STAGE0_ELAN), work / "cache")
        (work / "Claims.lean").write_text(CLAIMS)
        ts = oracle(work / "Claims.lean", upstream="minimal")
        sigs = loop.signatures(ts, lean, work / "signatures")
        config = loop.search_config(ts, loop.DEFAULT_HEARTBEATS)
        info = runinfo.RunInfo(argv=["fuzz"], config=config, refuto_commit="test", dirty=False, started="test",
                               parameters={"heartbeats": loop.DEFAULT_HEARTBEATS, "random_arm": True,
                                           "strong_steps": False})
        loop.run(ts, work / "run", loop.Budget(iterations=60), lean=lean, batch_size=15, jobs=4, seed=1, sigs=sigs,
                 info=info)
        yield Searched(ts, lean, work / "run", sigs)


@pytest.mark.lean
def test_every_certificate_of_a_search_replays_at_its_recorded_assignment(searched: Searched, tmp_path: Path) -> None:
    run_dir = tmp_path / "run"
    shutil.copytree(searched.run_dir, run_dir)
    rows = loop.recheck(run_dir, searched.lean, target_set=searched.ts,
                        same_version=loop.same_version(run_dir, searched.ts))
    assert {row[0] for row in loop.recorded_findings(run_dir)} == {
        f"Claims/{name}" for name in ("small", "constrained", "short", "fixes_zero")}
    assert {row[1:] for row in rows} <= {("refuted", "none"), ("refuted", "propext")}, rows
    assert loop.assignment_checks(run_dir) == {key: "rebuilt" for key, _, _ in rows}


@pytest.mark.lean
def test_a_certificate_an_earlier_version_wrote_replays(searched: Searched) -> None:
    _, _, certificate = searched.finding("small")
    old = certificate
    for before, now in archived.RENAMED[:9]:
        old = old.replace(now, before)
    assert old != certificate and archived.current(old) == certificate
    check = searched.check("small", old)
    assert (check.status, check.assignment) == ("refuted", "rebuilt"), check


@pytest.mark.lean
@pytest.mark.parametrize(("const", "statement", "proof"), [
    ("Claims.data", "@Claims.data", "fun x => x.elim0"),  # a `def` whose type is no proposition
    ("Claims.poly", "@Claims.poly.{0}", "fun h => nomatch h Bool true false"),
])
def test_a_definition_and_a_universe_polymorphic_claim_are_verified(
        searched: Searched, const: str, statement: str, proof: str) -> None:
    target = replace(searched.target("small"), id=const.replace(".", "/"), const=const)
    ts = replace(searched.ts, targets=[target])
    key = "cd" * 32
    name = render.candidate_name(key)
    text = f"theorem {name} : (type_of% {statement}) → False := {proof}\n"
    check = loop.verify_certificate(searched.lean, None, ts, target, key,
                                    render.render_batch(ts, [(target, name, text)]), signature=Signature(universes=0, binders=()),
                                    assignment=[], same_version=False)
    assert check.status == "refuted" and check.assignment == "other-version", check


@pytest.mark.lean
def test_a_certificate_at_other_objects_is_rejected(searched: Searched) -> None:
    """It refutes the claim, but not at the assignment the run reports."""
    _, assignment, certificate = searched.finding("small")
    [(_, key)] = assignment
    number = key.removesuffix(":ℕ")
    other = certificate.replace(f"({number} : ℕ)", "(123 : ℕ)")
    assert other != certificate
    check = searched.check("small", other)
    assert check.status == "error" and "not the candidate of its recorded assignment" in check.detail
    assert searched.check("small", other, same_version=False).status == "refuted"


@pytest.mark.lean
def test_forged_output_fools_one_process_and_not_two(searched: Searched, tmp_path: Path) -> None:
    key, _, _ = searched.finding("small")
    name = render.candidate_name(key)
    report = json.dumps(f"'{name}' does not depend on any axioms\nrefuto.kernel\t{name}\ttrue\n")
    forged = searched.with_code("small", f'  let child ← IO.Process.spawn {{ cmd := "printf", args := #["%s", {report}] }}\n'
                                         "  let _ ← child.wait\n  (IO.Process.exit 0 : IO Unit)\n")
    # The candidate itself proves nothing.
    forged = forged.replace(" → False := by\n", " → False := by\n  sorry\n  done\n", 1)
    # Checked in the process that runs the certificate, the forged report is believed.
    assert loop._replay(tmp_path, searched.lean, None, key, forged) == ("refuted", "none")
    check = searched.check("small", forged, same_version=False)
    assert check.status == "error" and "left no proof term" in check.detail, check


@pytest.mark.lean
def test_a_forged_proof_term_and_verdict_are_rejected(searched: Searched) -> None:
    verdict = json.dumps(json.dumps({"nonce": "", "status": "accepted", "detail": "", "axioms": []}))
    term = json.dumps('{"nodes":[["nat",0]]}')
    forged = searched.with_code("small", f'  IO.FS.writeFile "/job/proof.json" {term}\n'
                                         f'  IO.FS.writeFile "/job/verified.json" {verdict}\n'
                                         "  (IO.Process.exit 0 : IO Unit)\n")
    check = searched.check("small", forged, same_version=False)
    assert check.status == "error" and "certificate verification failed" in check.detail, check


@pytest.mark.lean
@pytest.mark.parametrize("name", ["proof.json", "lean.log"])
def test_links_a_certificate_leaves_in_its_job_are_not_followed(searched: Searched, tmp_path: Path, name: str) -> None:
    outside = tmp_path / "outside"
    outside.write_text("untouched")
    forged = searched.with_code("small", "  let _ ← IO.Process.run { cmd := \"ln\", args := "
                                         f'#["-sf", {json.dumps(str(outside))}, "/job/{name}"] }}\n'
                                         "  (IO.Process.exit 0 : IO Unit)\n")
    check = searched.check("small", forged, same_version=False)
    assert check.status == "error", check
    assert ("not a regular file" in check.detail) == (name == "proof.json")
    assert outside.read_text() == "untouched"


@pytest.mark.lean
def test_replay_of_a_search_run_takes_its_claims_from_the_target_set(
        searched: Searched, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    class Campaigns:
        def target_set(self, spec: str) -> TargetSet:
            assert spec == "claims"
            return searched.ts

    run_dir = tmp_path / "run"
    shutil.copytree(searched.run_dir, run_dir)
    key, _, certificate = searched.finding("small")
    for other in (run_dir / "findings").glob("*.lean"):
        if other.stem != key:
            other.unlink()
    [row] = [line for line in (run_dir / "findings.tsv").read_text().splitlines(keepends=True) if key in line]
    (run_dir / "findings.tsv").write_text(row)
    monkeypatch.setattr(audit_cli, "load_upstream", lambda _: searched.lean.up)
    app = cli.create_app(campaigns=Campaigns())
    argv = ["replay", str(run_dir), "claims"]
    assert app(argv, standalone_mode=False) == 0
    assert "1 certificates, 0 not confirmed" in capsys.readouterr().out
    # A certificate of a trivial statement passes Lean; it is not one of the claim.
    name = render.candidate_name(key)
    path = run_dir / "findings" / f"{key}.lean"
    path.write_text(certificate.replace(f"theorem {name} : (type_of% @Claims.small) → False := by\n",
                                        f"theorem {name} : True := trivial\nexample : (n : Nat) → n = n := by\n"))
    assert app(argv, standalone_mode=False) == 1
    assert "1 certificates, 1 not confirmed" in capsys.readouterr().out
