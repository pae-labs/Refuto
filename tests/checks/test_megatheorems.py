"""PaperLib megatheorem subjects and the cited result their annotations name."""
import json
from pathlib import Path

from refuto.checks.megatheorems import cited_result, is_megatheorem_subject


def test_a_megatheorem_subject_is_one_whose_own_axiom_backs_it() -> None:
    """The using theorem lists the same axiom, but it names another theorem."""
    private = "_private.PaperLib.X.0.PaperLib.Foo.bar.megatheoremAx"
    assert is_megatheorem_subject("PaperLib.Foo.bar", (private,))
    assert is_megatheorem_subject("PaperLib.Foo.bar", ("PaperLib.Foo.bar.megatheoremAx",))
    assert not is_megatheorem_subject("PaperLib.Foo.uses_bar", (private,))
    assert not is_megatheorem_subject("PaperLib.Foo.bar", ("propext", "Classical.choice"))


def test_the_cited_result_comes_from_paperlibs_annotations(tmp_path: Path) -> None:
    """A citation names the work the megatheorem's statement has to be checked against."""
    module = "PaperLib.Demo"
    path = tmp_path / ".lake" / "packages" / "PaperLib" / "annotations" / "PaperLib" / "Demo.jsonl"
    path.parent.mkdir(parents=True)
    entries = [
        {"kind": "exposition", "object": [{"type": "lean", "location": {"module": module}}],
         "subject": [{"citation": {"title": "Not about a declaration"}}]},
        {"kind": "theorem",
         "object": [{"type": "lean", "location": {"module": module, "declaration": "PaperLib.Demo.big"}}],
         "subject": [{"citation": {"title": "A big theorem"}, "identifiers": {"arxiv": "0903.0056"}}]},
    ]
    path.write_text("".join(json.dumps(entry) + "\n" for entry in entries))
    assert cited_result(tmp_path, module, "PaperLib.Demo.big") == "A big theorem (arXiv:0903.0056)"
    assert cited_result(tmp_path, module, "PaperLib.Demo.other") is None
    assert cited_result(tmp_path, "PaperLib.Missing", "PaperLib.Missing.big") is None
