"""Step 3, statement, by hand: the review of whole-statement readings the fixed chain did not prove.

`prove-readings` tries a fixed tactic chain on the reading `R` of each
whole-statement claim `(type_of% @Decl) ↔ R`. A claim it does not prove gets a
review by hand, with one of four verdicts:

  reading-proved     a proof of `R`, from `Decl` and the release's other facts
  reading-refuted    a proof of `¬ R`
  differs-undecided  `R` is not what the published statement says, and no
                     proof either way was found; the record says how they differ
  reference-wrong    the reference transcribes the manuscript incorrectly; the
                     record gives the correct reading

The first two carry a certificate: one standalone Lean file against the
binding's solution module, as `prove-readings` writes it, with a proof by hand
in place of the chain. Its frame is fixed. It starts with the file
`prove-readings` would write up to the attempt (the imports with the
solution, the helpers, the reference block as it stands in `samples/`), then
`namespace` and the reference's opens; it ends with the axiom report and the
kernel query for

    theorem Claim.proved : reading_of% (@Claim) (@Decl) := …      -- reading-proved
    theorem Claim.refuted : ¬ reading_of% (@Claim) (@Decl) := …   -- reading-refuted

What lies between (auxiliary lemmas and that theorem) is free text, and must
be read. `replay` checks the frame against the current reference file (the
helper Reading.lean may be the one the file was written with,
archived.READINGS), runs
each file alone, and accepts it with the rule of every other certificate:
one axiom report, the three standard axioms only, and the kernel has it.

A proof of `R` shows that the transcribed claim is a theorem over the
release's definitions; it does not show that `R` and the published statement
say the same thing (docs/theory-en.md).
"""
from __future__ import annotations

import tempfile
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Literal, Self

from pydantic import BaseModel, ConfigDict, model_validator

from ..kernel import archived, targets
from ..kernel.axioms import KERNEL_REPORT, kernel_query, verdict
from ..kernel.lean import reached
from ..search.loop import Runner
from . import statement_prove

type ReviewVerdict = Literal["reading-proved", "reading-refuted", "differs-undecided", "reference-wrong"]
type CertificateKind = Literal["proved", "refuted"]
type ReplayStatus = Literal["checked", "rejected", "unfinished"]

CERTIFIED: dict[ReviewVerdict, CertificateKind] = {"reading-proved": "proved", "reading-refuted": "refuted"}
TIMEOUT: float = 1800  # seconds for one certificate


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ReviewEntry(_Record):
    """The review of one whole-statement claim: which reading, which verdict, and why."""

    oracle: str  # as the reference manifest names it
    claim: str
    upstream: str
    solution_module: str
    theorem: str
    verdict: ReviewVerdict
    certificate: str | None  # the Lean file, relative to the record's directory
    manuscript: str  # where the manuscript states the claim
    reason: str

    @model_validator(mode="after")
    def _certificate_iff_certified(self) -> Self:
        if (self.certificate is not None) != (self.verdict in CERTIFIED):
            raise ValueError(f"{self.oracle} {self.claim}: a certificate goes with, and only with, "
                             f"the verdicts {', '.join(CERTIFIED)}")
        return self


class ReviewRecord(_Record):
    manifest: str  # the reference manifest, relative to the record's directory
    entries: list[ReviewEntry]

    @model_validator(mode="after")
    def _one_entry_per_claim(self) -> Self:
        keys = [(e.oracle, e.claim) for e in self.entries]
        if len(set(keys)) != len(keys):
            raise ValueError("one entry per (reference file, claim)")
        return self


class ReplayRow(_Record):
    oracle: str
    claim: str
    certificate: str
    status: ReplayStatus  # checked: proved with the standard axioms and in the kernel
    detail: str
    uses_theorem: bool | None  # `proved` certificates only: whether the proof refers to `Decl`


def kind_of(entry: ReviewEntry) -> CertificateKind:
    if entry.verdict not in CERTIFIED:
        raise ValueError(f"{entry.oracle} {entry.claim}: verdict {entry.verdict} has no certificate")
    return CERTIFIED[entry.verdict]


def theorem_name(ts: targets.TargetSet, claim: str, kind: CertificateKind) -> str:
    return f"{statement_prove.namespace(ts, claim)}.{claim}.{kind}"


def statement(claim: str, theorem: str, kind: CertificateKind) -> str:
    """The certificate's theorem up to `:=`."""
    negation = "¬ " if kind == "refuted" else ""
    return f"theorem {claim}.{kind} : {negation}reading_of% (@{claim}) (@{theorem}) :="


def frame(ts: targets.TargetSet, job: statement_prove.Job, kind: CertificateKind,
          reading: str | None = None) -> tuple[str, str]:
    """The fixed text before and after the proof by hand; `reading` as statement_prove.preamble takes it."""
    ns = statement_prove.namespace(ts, job.claim)
    name = theorem_name(ts, job.claim, kind)
    opens = f"open {' '.join(ts.opens)}\n\n" if ts.opens else ""
    uses = f"#fuzz_uses {name} {job.theorem}\n" if kind == "proved" else ""
    return (f"{statement_prove.preamble(ts, job, reading)}namespace {ns}\n\n{opens}",
            f"\nend {ns}\n\n#print axioms {name}\n{uses}" + kernel_query([name]))


def render(ts: targets.TargetSet, job: statement_prove.Job, kind: CertificateKind, body: str) -> str:
    """A certificate file: the frame around `body`, which holds the theorem and any lemmas it needs."""
    before, after = frame(ts, job, kind)
    return before + body.strip("\n") + "\n" + after


def frame_error(ts: targets.TargetSet, job: statement_prove.Job, kind: CertificateKind, text: str) -> str | None:
    """Why `text` is not a certificate of this claim and kind, or None if its frame is right.

    An archived certificate is compared as `archived.current` reads it, and may inline an earlier
    Reading.lean (archived.READINGS) in place of the current one."""
    text = archived.current(text)
    frames = [frame(ts, job, kind, reading) for reading in (None, *archived.READINGS)]
    starts = [(before, after) for before, after in frames if text.startswith(before)]
    if not starts:
        return "the file does not start with the reference and imports as they stand"
    before, after = starts[0]
    if not text.endswith(after):
        return "the file does not end with the reports for the certificate's theorem"
    body = text[len(before):len(text) - len(after)]
    head = statement(job.claim, job.theorem, kind)
    if sum(line.startswith(head) for line in body.splitlines()) != 1:
        return f"the file does not state `{head}` once, at the start of a line"
    return None


def job_of(entry: ReviewEntry, manifest_dir: Path,
           challenge_modules: Callable[[tuple[str, str, str]], tuple[str, ...]],
           solutions: Callable[[str], Mapping[str, str]]) -> statement_prove.Job:
    """The claim's job, as `prove-readings` makes it; `solutions` is statement_prove.solutions_of per upstream."""
    path = (manifest_dir / entry.oracle).resolve(strict=True)
    own = challenge_modules((entry.upstream, entry.solution_module, entry.theorem))
    return statement_prove.Job(
        oracle=entry.oracle, path=path, claim=entry.claim,
        upstream=entry.upstream, solution_module=entry.solution_module, theorem=entry.theorem,
        challenge_modules=own,
        other_challenges=statement_prove.other_challenges(targets.oracle(path).imports, own,
                                                          solutions(entry.upstream)))


def check(entry: ReviewEntry, record_dir: Path, job: statement_prove.Job, runner: Runner, work: Path,
          timeout: float = TIMEOUT) -> ReplayRow:
    """Check one certificate's frame, then run it alone in `work`."""
    kind = kind_of(entry)
    cert = entry.certificate or ""
    ts = targets.oracle(job.path)
    text = (record_dir / cert).read_text()
    base = dict(oracle=entry.oracle, claim=entry.claim, certificate=cert)
    error = frame_error(ts, job, kind, text)
    if error is not None:
        return ReplayRow(**base, status="rejected", detail=error, uses_theorem=None)
    name = theorem_name(ts, entry.claim, kind)
    res = runner.run(work, text, timeout=timeout)
    if not reached(res, f"{KERNEL_REPORT}{name}\t", work / "lean.log"):
        return ReplayRow(**base, status="unfinished", detail=f"Lean stopped (exit status {res.returncode})",
                         uses_theorem=None)
    status, detail = verdict(res.output, name)
    uses = statement_prove.uses_of(res.output, name) if kind == "proved" else None
    return ReplayRow(**base, status="checked" if status == "refuted" else "rejected", detail=detail,
                     uses_theorem=uses)


def replay(record_path: Path, runner_for: Callable[[str], Runner],
           challenge_modules: Callable[[tuple[str, str, str]], tuple[str, ...]],
           solutions: Callable[[str], Mapping[str, str]],
           timeout: float = TIMEOUT) -> list[ReplayRow]:
    """Check every certificate of a review record; logs go to a temporary directory."""
    record = ReviewRecord.model_validate_json(record_path.read_text())
    record_dir = record_path.parent
    manifest_dir = (record_dir / record.manifest).resolve(strict=True).parent
    rows: list[ReplayRow] = []
    with tempfile.TemporaryDirectory(prefix="refuto-review-") as tmp:
        for number, entry in enumerate(record.entries, 1):
            if entry.certificate is None:
                continue
            job = job_of(entry, manifest_dir, challenge_modules, solutions)
            rows.append(check(entry, record_dir, job, runner_for(entry.upstream), Path(tmp) / f"{number:04d}",
                              timeout))
    return rows
