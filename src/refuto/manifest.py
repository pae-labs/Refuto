"""Read the Stage 0 manifests under samples/.

A manifest is the input of one check. `samples/upstreams.toml` pins the
releases; `samples/<name>.toml` describes one sample. Project audits use explicit input paths.

`upstreams`, `sample`, `seed` and `generated` return the validated tables and
raise `Bad` on the first problem; the rest of the package calls them. The
shell scripts use the command line.

Usage: manifest.py <command>
  check                 validate every manifest
  list [artifacts|controls|mutated|generated|nearmiss|upstreams]
  upstream <name>       shell assignments for one upstream
  sample <name>         shell assignments for one sample
  mutants <name>        one line per edit: id, judgement, instance, proof
                        file, sed
  generated <name>      one line per generated edit, as for `mutants`, with
                        no judgement (`-`)
  nearmiss <name>       shell assignments for the near-miss table, then one
                        line per dropped field: id, field, judgement, proof
                        file or `-`, sed
  seed <file>           validate a seed (samples/seeds/)
  seed-info <file>      shell assignments for one seed

`upstream` and `sample` print `name=value` lines quoted for bash `eval`. Every
command validates what it reads and exits 1 with a message on the first
problem, so the runner never works from a half-read manifest.

REFUTO_DATA_ROOT selects the tree containing samples/ and stage0/.
REFUTO_STAGE0_SAMPLES names another directory to read the sample manifests
from, absolute or relative to the repository; the samples a sandboxed writer
produced live in such a directory (stage0/auto/<sample>/). The upstreams are
always those of samples/upstreams.toml, and every path inside a manifest is
relative to the repository.
"""
import pathlib
import re
import shlex
import sys
import tomllib

from .data_paths import data_root, display_path, generated_dir, samples_dir
from .data_paths import rooted as rooted

NAME = re.compile(r"[a-z0-9][a-z0-9-]*\Z")
MODULE = re.compile(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)*\Z")
DECL = re.compile(r"[^\s'\"]+\Z")
SHA1 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
# A release candidate (`v4.33.0-rc2`) is a toolchain a release may pin.
TOOLCHAIN = re.compile(r"leanprover/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?)\Z")
RELPATH = re.compile(r"(?!/)(?!.*(^|/)\.\.(/|$))[^\s]+\Z")


class Bad(Exception):
    pass


def take(table, where, spec):
    """Check `table` against `spec` = {key: (type, required)} and return it.

    Unknown keys are errors: a misspelt field must not be silently ignored.
    """
    if not isinstance(table, dict):
        raise Bad(f"{where}: expected a table")
    for key in table:
        if key not in spec:
            raise Bad(f"{where}: unknown field `{key}`")
    for key, (kind, required) in spec.items():
        if key not in table:
            if required:
                raise Bad(f"{where}: missing field `{key}`")
            continue
        if not isinstance(table[key], kind):
            raise Bad(f"{where}.{key}: expected {kind.__name__}")
    return table


def match(pattern, value, where):
    if not pattern.match(value):
        raise Bad(f"{where}: `{value}` is not well formed")
    return value


def str_list(value, pattern, where):
    for item in value:
        if not isinstance(item, str):
            raise Bad(f"{where}: expected a list of strings")
        match(pattern, item, where)
    if len(set(value)) != len(value):
        raise Bad(f"{where}: repeated entry")
    return value


def load_toml(path):
    try:
        with open(path, "rb") as handle:
            return tomllib.load(handle)
    except FileNotFoundError:
        raise Bad(f"{shown(path)}: not found")
    except tomllib.TOMLDecodeError as err:
        raise Bad(f"{shown(path)}: {err}")


def shown(path: str | pathlib.Path) -> str:
    path = pathlib.Path(path).resolve()
    return display_path(path)


def upstreams(repo_root: pathlib.Path | None = None) -> dict[str, dict[str, str]]:
    out = {}
    for name, table in load_toml((repo_root or data_root()) / "samples" / "upstreams.toml").items():
        where = f"upstreams.toml [{name}]"
        match(NAME, name, where)
        take(table, where, {
            "repository": (str, True),
            "commit": (str, True),
            "workspace": (str, True),
            "lean_dir": (str, True),
            "toolchain": (str, True),
        })
        match(SHA1, table["commit"], f"{where}.commit")
        match(NAME, table["workspace"], f"{where}.workspace")
        if table["lean_dir"] != ".":
            match(RELPATH, table["lean_dir"], f"{where}.lean_dir")
        version = TOOLCHAIN.match(table["toolchain"])
        if not version:
            raise Bad(f"{where}.toolchain: expected leanprover/lean4:vX.Y.Z or vX.Y.Z-rcN")
        out[name] = dict(table, lean_version=version.group(1))
    return out


def sample_names() -> list[str]:
    return sorted(p.stem for p in samples_dir().glob("*.toml") if p.stem != "upstreams")


def sample(name):
    match(NAME, name, "sample name")
    root = data_root()
    path = samples_dir() / f"{name}.toml"
    where = path.name
    doc = take(load_toml(path), where, {
        "upstream": (str, True),
        "claim": (dict, True),
        "solution": (dict, False),
        "evidence": (dict, True),
        "mutation": (dict, False),
        "nearmiss": (dict, False),
    })
    if doc["upstream"] not in upstreams():
        raise Bad(f"{where}: unknown upstream `{doc['upstream']}`")

    claim = take(doc["claim"], f"{where} [claim]", {
        "source": (str, True),
        "manuscript": (str, False),
        "reading": (str, False),
    })
    if "manuscript" in claim:
        match(RELPATH, claim["manuscript"], f"{where} [claim].manuscript")

    if "solution" in doc:
        solution = take(doc["solution"], f"{where} [solution]", {
            "module": (str, True),
            "declaration": (str, True),
            "comparator_config": (str, True),
        })
        match(MODULE, solution["module"], f"{where} [solution].module")
        match(DECL, solution["declaration"], f"{where} [solution].declaration")
        match(RELPATH, solution["comparator_config"], f"{where} [solution].comparator_config")

    ev_where = f"{where} [evidence]"
    evidence = take(doc["evidence"], ev_where, {
        "file": (str, True),
        "namespace": (str, True),
        "imports": (list, True),
        "match": (list, False),
        "discrepancy": (list, False),
        "discrepancy_names_file": (str, False),
        "source": (dict, False),
    })
    match(RELPATH, evidence["file"], f"{ev_where}.file")
    if not (root / evidence["file"]).is_file():
        raise Bad(f"{ev_where}.file: {evidence['file']} not found")
    match(MODULE, evidence["namespace"], f"{ev_where}.namespace")
    str_list(evidence["imports"], MODULE, f"{ev_where}.imports")
    evidence["match"] = str_list(evidence.get("match", []), DECL, f"{ev_where}.match")
    discrepancy = str_list(evidence.get("discrepancy", []), DECL, f"{ev_where}.discrepancy")
    if "discrepancy_names_file" in evidence:
        if discrepancy:
            raise Bad(f"{ev_where}: give `discrepancy` or `discrepancy_names_file`, not both")
        names = root / match(RELPATH, evidence["discrepancy_names_file"],
                             f"{ev_where}.discrepancy_names_file")
        if not names.is_file():
            raise Bad(f"{ev_where}.discrepancy_names_file: not found")
        discrepancy = str_list(names.read_text().split(), DECL, str(names.name))
    evidence["discrepancy"] = discrepancy
    if not evidence["match"] and not discrepancy:
        raise Bad(f"{ev_where}: no evidence names declared")
    if set(evidence["match"]) & set(discrepancy):
        raise Bad(f"{ev_where}: a name is listed as both match and discrepancy")
    if "source" in evidence:
        source = take(evidence["source"], f"{ev_where}.source", {
            "file": (str, True),
            "sha256": (str, True),
        })
        match(RELPATH, source["file"], f"{ev_where}.source.file")
        match(SHA256, source["sha256"], f"{ev_where}.source.sha256")

    if "mutation" in doc:
        mu_where = f"{where} [mutation]"
        mutation = take(doc["mutation"], mu_where, {
            "chain": (list, True),
            "edit": (list, True),
        })
        str_list(mutation["chain"], RELPATH, f"{mu_where}.chain")
        if not mutation["chain"]:
            raise Bad(f"{mu_where}.chain: empty")
        if not evidence["match"]:
            raise Bad(f"{mu_where}: a mutation table needs `match` instances to test")
        seen = set()
        for edit in mutation["edit"]:
            take(edit, f"{mu_where}.edit", {
                "id": (str, True),
                "sed": (str, True),
                "instance_false": (bool, True),
                "reason": (str, True),
                "instance": (str, False),
                "proof": (str, False),
            })
            # A judgement can be backed by a Lean proof about one named
            # instance: that it is false under the edit (`instance_false =
            # true`) or that it is still true (`false`). The two fields come
            # together.
            if ("instance" in edit) != ("proof" in edit):
                raise Bad(f"{mu_where}.edit {edit['id']}: give `instance` and `proof` together")
            if "instance" in edit:
                if edit["instance"] not in evidence["match"]:
                    raise Bad(f"{mu_where}.edit {edit['id']}: `{edit['instance']}` "
                              "is not a `match` instance")
                match(RELPATH, edit["proof"], f"{mu_where}.edit {edit['id']}.proof")
                if not (root / edit["proof"]).is_file():
                    raise Bad(f"{mu_where}.edit {edit['id']}.proof: {edit['proof']} not found")
            match(NAME, edit["id"], f"{mu_where}.edit.id")
            if edit["id"] == "identity" or edit["id"] in seen:
                raise Bad(f"{mu_where}.edit: id `{edit['id']}` is reserved or repeated")
            seen.add(edit["id"])
            if "\t" in edit["sed"] or "\n" in edit["sed"] or not edit["sed"]:
                raise Bad(f"{mu_where}.edit {edit['id']}: sed program must be one line, no tabs")

    if "nearmiss" in doc:
        nm_where = f"{where} [nearmiss]"
        if "solution" not in doc:
            raise Bad(f"{nm_where}: a near-miss table needs a [solution] to recompile")
        nearmiss = take(doc["nearmiss"], nm_where, {
            "file": (str, True),
            "namespace": (str, True),
            "binders": (str, False),
            "hypothesis": (str, False),
            "options": (list, False),
            "drop": (list, True),
        })
        match(RELPATH, nearmiss["file"], f"{nm_where}.file")
        match(MODULE, nearmiss["namespace"], f"{nm_where}.namespace")
        for key in ("binders", "hypothesis"):
            if key in nearmiss and ("\n" in nearmiss[key] or not nearmiss[key].strip()):
                raise Bad(f"{nm_where}.{key}: must be one nonempty line")
        for option in nearmiss.get("options", []):
            if not isinstance(option, str) or not re.fullmatch(r"[\w.]+ \S+", option):
                raise Bad(f"{nm_where}.options: `{option}` is not `name value`")
        if not nearmiss["drop"]:
            raise Bad(f"{nm_where}.drop: empty")
        seen = set()
        for drop in nearmiss["drop"]:
            take(drop, f"{nm_where}.drop", {
                "id": (str, True),
                "field": (str, True),
                "sed": (str, True),
                "judgement": (str, True),
                "reason": (str, True),
                "proof": (str, False),
            })
            # A dropped field is judged by hand. `refuted`: the target
            # theorem is false for the wider class; `same-class`: the field
            # follows from the rest, so the class does not change; `holds`:
            # the class is wider and the target theorem still holds for it.
            # A Lean proof fragment backs the first two. For `holds` the
            # upstream proof is the evidence when it still proves the target;
            # otherwise a fragment proves the target for the wider class from
            # the upstream theorem (scripts/stage0.sh checks which applies).
            where_drop = f"{nm_where}.drop {drop.get('id')}"
            match(NAME, drop["id"], f"{nm_where}.drop.id")
            if drop["id"] == "identity" or drop["id"] in seen:
                raise Bad(f"{nm_where}.drop: id `{drop['id']}` is reserved or repeated")
            seen.add(drop["id"])
            match(re.compile(r"[A-Za-z_][\w']*\Z"), drop["field"], f"{where_drop}.field")
            if drop["judgement"] not in ("refuted", "same-class", "holds"):
                raise Bad(f"{where_drop}.judgement: `{drop['judgement']}` is not refuted, same-class or holds")
            if drop["judgement"] != "holds" and "proof" not in drop:
                raise Bad(f"{where_drop}: a `{drop['judgement']}` judgement needs a proof")
            if "proof" in drop:
                match(RELPATH, drop["proof"], f"{where_drop}.proof")
                if not (root / drop["proof"]).is_file():
                    raise Bad(f"{where_drop}.proof: {drop['proof']} not found")
            if drop["judgement"] == "same-class" and not ("binders" in nearmiss and "hypothesis" in nearmiss):
                raise Bad(f"{where_drop}: a `same-class` judgement needs [nearmiss].binders and .hypothesis")
            if "\t" in drop["sed"] or "\n" in drop["sed"] or not drop["sed"]:
                raise Bad(f"{where_drop}: sed program must be one line, no tabs")
    return doc


def seed(path):
    """Validate a seed: the half of a manifest a person writes before a writer runs.

    A seed has the manifest's `upstream`, `[claim].source`, the optional
    `[claim].manuscript` and `[solution]`, and a table `[seed]` that the
    sample manifest does not have:

      imports            the modules the evidence may import ([evidence].imports)
      chain              the definition modules an edit recompiles ([mutation].chain)
      example            the finished sample shown to the writer (default seymour)
      manuscript_url     where to fetch the manuscript when the release has none,
      manuscript_sha256  and its hash; give both or neither, and not together
                         with [claim].manuscript
      manuscript_pages   optional: the first and last page (from 1) of the PDF to
                         give the writer, when the PDF holds more than the paper
    """
    path = pathlib.Path(path)
    where = path.name
    doc = take(load_toml(path), where, {
        "upstream": (str, True),
        "claim": (dict, True),
        "solution": (dict, True),
        "seed": (dict, True),
    })
    if doc["upstream"] not in upstreams():
        raise Bad(f"{where}: unknown upstream `{doc['upstream']}`")
    claim = take(doc["claim"], f"{where} [claim]", {
        "source": (str, True),
        "manuscript": (str, False),
    })
    solution = take(doc["solution"], f"{where} [solution]", {
        "module": (str, True),
        "declaration": (str, True),
        "comparator_config": (str, True),
    })
    match(MODULE, solution["module"], f"{where} [solution].module")
    match(DECL, solution["declaration"], f"{where} [solution].declaration")
    match(RELPATH, solution["comparator_config"], f"{where} [solution].comparator_config")
    extra = take(doc["seed"], f"{where} [seed]", {
        "imports": (list, True),
        "chain": (list, True),
        "example": (str, False),
        "manuscript_url": (str, False),
        "manuscript_sha256": (str, False),
        "manuscript_pages": (list, False),
    })
    str_list(extra["imports"], MODULE, f"{where} [seed].imports")
    str_list(extra["chain"], RELPATH, f"{where} [seed].chain")
    if not extra["imports"] or not extra["chain"]:
        raise Bad(f"{where} [seed]: `imports` and `chain` must not be empty")
    extra.setdefault("example", "seymour")
    match(NAME, extra["example"], f"{where} [seed].example")
    if ("manuscript_url" in extra) != ("manuscript_sha256" in extra):
        raise Bad(f"{where} [seed]: give `manuscript_url` and `manuscript_sha256` together")
    if ("manuscript_url" in extra) == ("manuscript" in claim):
        raise Bad(f"{where}: give exactly one of [claim].manuscript and [seed].manuscript_url")
    if "manuscript" in claim:
        match(RELPATH, claim["manuscript"], f"{where} [claim].manuscript")
    else:
        if not extra["manuscript_url"].startswith("https://"):
            raise Bad(f"{where} [seed].manuscript_url: expected an https URL")
        match(SHA256, extra["manuscript_sha256"], f"{where} [seed].manuscript_sha256")
    pages = extra.get("manuscript_pages")
    if pages is not None and not (len(pages) == 2 and all(isinstance(x, int) for x in pages)
                                  and 1 <= pages[0] <= pages[1]):
        raise Bad(f"{where} [seed].manuscript_pages: expected [first, last], from 1")
    return doc


def generated(name):
    """Read samples/generated/<name>.toml, the edits mutate.py wrote.

    The edits have the fields of a manifest's [[mutation.edit]], except that
    the judgement (`instance_false`, `reason`) may be absent and no judgement
    proof is given; `kind`, `declaration`, `declaration_kind`, `line` and
    `span` say where the generator made the edit; `statement` lists the
    declarations the target's statement names. `file` must be the first
    file of the sample's chain.
    """
    doc = sample(name)
    path = generated_dir() / f"{name}.toml"
    where = f"generated/{name}.toml"
    gen = take(load_toml(path), where, {
        "sample": (str, True), "file": (str, True), "definitions_sha256": (str, True),
        "declarations": (list, True), "statement": (list, False), "mutation": (dict, False),
    })
    if gen["sample"] != name:
        raise Bad(f"{where}: `sample` is {gen['sample']}")
    if "mutation" not in doc or gen["file"] != doc["mutation"]["chain"][0]:
        raise Bad(f"{where}: `file` is not the first file of the sample's chain")
    edits = take(gen.get("mutation", {"edit": []}), f"{where} [mutation]", {"edit": (list, True)})["edit"]
    seen = set()
    for edit in edits:
        take(edit, f"{where} edit", {
            "id": (str, True), "sed": (str, True), "instance_false": (bool, False),
            "reason": (str, False), "kind": (str, True), "declaration": (str, True),
            "declaration_kind": (str, True), "line": (int, True), "span": (list, True),
        })
        match(NAME, edit["id"], f"{where} edit.id")
        if edit["id"] == "identity" or edit["id"] in seen:
            raise Bad(f"{where}: id `{edit['id']}` is reserved or repeated")
        seen.add(edit["id"])
        if "\t" in edit["sed"] or "\n" in edit["sed"] or not edit["sed"]:
            raise Bad(f"{where} edit {edit['id']}: sed program must be one line, no tabs")
    return edits


def emit(pairs):
    for key, value in pairs:
        if isinstance(value, list):
            value = " ".join(value)
        print(f"{key}={shlex.quote(value)}")


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    command, args = argv[1], argv[2:]
    if command == "check" and not args:
        ups = upstreams()
        for name in sample_names():
            sample(name)
        print(f"{len(ups)} upstreams, {len(sample_names())} samples: ok")
    elif command == "list" and len(args) <= 1:
        which = args[0] if args else "all"
        if which == "upstreams":
            print("\n".join(upstreams()))
            return
        if which == "generated":
            for name in sample_names():
                if (generated_dir() / f"{name}.toml").is_file() and "mutation" in sample(name):
                    print(name)
            return
        if which not in ("all", "artifacts", "controls", "mutated", "nearmiss"):
            raise Bad(f"list: unknown selection `{which}`")
        for name in sample_names():
            doc = sample(name)
            keep = {
                "all": True,
                "artifacts": "solution" in doc,
                "controls": "solution" not in doc,
                "mutated": "mutation" in doc,
                "nearmiss": "nearmiss" in doc,
            }[which]
            if keep:
                print(name)
    elif command == "upstream" and len(args) == 1:
        ups = upstreams()
        if args[0] not in ups:
            raise Bad(f"unknown upstream `{args[0]}`")
        up = ups[args[0]]
        emit([
            ("upstream_name", args[0]),
            ("upstream_repository", up["repository"]),
            ("upstream_commit", up["commit"]),
            ("upstream_workspace", up["workspace"]),
            ("upstream_lean_dir", up["lean_dir"]),
            ("upstream_toolchain", up["toolchain"]),
            ("upstream_lean_version", up["lean_version"]),
        ])
    elif command == "sample" and len(args) == 1:
        doc = sample(args[0])
        solution = doc.get("solution", {})
        evidence = doc["evidence"]
        source = evidence.get("source", {})
        emit([
            ("sample_upstream", doc["upstream"]),
            ("claim_source", doc["claim"]["source"]),
            ("claim_manuscript", doc["claim"].get("manuscript", "")),
            ("solution_module", solution.get("module", "")),
            ("solution_decl", solution.get("declaration", "")),
            ("comparator_config", solution.get("comparator_config", "")),
            ("evidence_file", str(data_root() / evidence["file"])),
            ("evidence_ns", evidence["namespace"]),
            ("evidence_imports", evidence["imports"]),
            ("evidence_match", evidence["match"]),
            ("evidence_discrepancy", evidence["discrepancy"]),
            ("evidence_source", source.get("file", "")),
            ("evidence_source_sha256", source.get("sha256", "")),
            ("mutation_chain", doc.get("mutation", {}).get("chain", [])),
        ])
    elif command == "mutants" and len(args) == 1:
        doc = sample(args[0])
        if "mutation" not in doc:
            raise Bad(f"{args[0]}: no [mutation] table")
        for edit in doc["mutation"]["edit"]:
            judged = "false" if edit["instance_false"] else "true"
            proof = str(data_root() / edit["proof"]) if "proof" in edit else "-"
            print(f"{edit['id']}\t{judged}\t{edit.get('instance', '-')}\t{proof}\t{edit['sed']}")
    elif command == "nearmiss" and len(args) == 1:
        doc = sample(args[0])
        if "nearmiss" not in doc:
            raise Bad(f"{args[0]}: no [nearmiss] table")
        nearmiss = doc["nearmiss"]
        emit([
            ("nearmiss_file", nearmiss["file"]),
            ("nearmiss_ns", nearmiss["namespace"]),
            ("nearmiss_binders", nearmiss.get("binders", "")),
            ("nearmiss_hypothesis", nearmiss.get("hypothesis", "")),
        ])
        print(f"nearmiss_options={shlex.quote(chr(9).join(nearmiss.get('options', [])))}")
        for drop in nearmiss["drop"]:
            proof = str(data_root() / drop["proof"]) if "proof" in drop else "-"
            print(f"drop\t{drop['id']}\t{drop['field']}\t{drop['judgement']}\t{proof}\t{drop['sed']}")
    elif command == "generated" and len(args) == 1:
        for edit in generated(args[0]):
            print(f"{edit['id']}\t-\t-\t-\t{edit['sed']}")
    elif command == "seed" and len(args) == 1:
        seed(args[0])
        print(f"{args[0]}: ok")
    elif command == "seed-info" and len(args) == 1:
        doc = seed(args[0])
        extra = doc["seed"]
        pages = extra.get("manuscript_pages")
        emit([
            ("sample_upstream", doc["upstream"]),
            ("claim_manuscript", doc["claim"].get("manuscript", "")),
            ("solution_module", doc["solution"]["module"]),
            ("solution_decl", doc["solution"]["declaration"]),
            ("comparator_config", doc["solution"]["comparator_config"]),
            ("seed_imports", extra["imports"]),
            ("seed_chain", extra["chain"]),
            ("seed_example", extra["example"]),
            ("manuscript_url", extra.get("manuscript_url", "")),
            ("manuscript_sha256", extra.get("manuscript_sha256", "")),
            ("manuscript_pages", f"{pages[0]}-{pages[1]}" if pages else ""),
        ])
    else:
        sys.exit(__doc__)


def cli(argv):
    try:
        main(argv)
    except Bad as err:
        print(f"stage0-manifest: {err}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    cli(sys.argv)
