"""`catalog.version()` hashes the catalog's content, all of it, and nothing else."""
import ast
import copy
import importlib.util
import json
import os
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest
from pydantic import ValidationError

from refuto.search import catalog
from refuto.search.catalog import CATALOG, Catalog

SOURCE = Path(catalog.__file__)

type Path_ = tuple[str | int, ...]


def _leaves(value: Any, path: Path_ = ()) -> Iterator[Path_]:
    if isinstance(value, dict):
        for key, item in value.items():
            yield from _leaves(item, (*path, key))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from _leaves(item, (*path, index))
    else:
        yield path


def _lists(value: Any, path: Path_ = ()) -> Iterator[Path_]:
    if isinstance(value, list):
        yield path
    items = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else []
    for key, item in items:
        yield from _lists(item, (*path, key))


def _at(data: Any, path: Path_) -> tuple[Any, str | int]:
    for key in path[:-1]:
        data = data[key]
    return data, path[-1]


def _changed(value: object) -> object:
    match value:
        case str():
            return f"{value}1"
        case bool():
            return not value
        case int():
            return value + 1
        case float():
            return value + 0.125
        case None:
            return 0
    raise AssertionError(f"a leaf of an unexpected type: {value!r}")


# Fields whose values a Literal fixes: another value does not validate, and the dump covers them.
# `operations` is a list of literals; `numbers`, a type variable's `fits`, a proof field's `type_spec` and a binder's
# `formula`, `solves`, `class_name` and `joint` may be None; a probe signature's formulas are made of literals
# (`rel`, `op`, `side`, the number `type` and the `card` of a term).
LITERAL_FIELDS: frozenset[str] = frozenset({"name", "domain", "codomain", "kind", "info", "operations", "numbers", "fits",
                                            "type_spec", "formula", "solves", "class_name", "joint", "rel", "op",
                                            "side", "type", "card"})


# Fields a validator ties to others: a pool member's cardinality is the number of elements it lists;
# binder references (`deps`, `index`) precede the binder containing them.
TIED_FIELDS: frozenset[str] = frozenset({"cardinality", "deps", "index"})


def _literal(path: Path_) -> bool:
    return (path[-1] in LITERAL_FIELDS | TIED_FIELDS
            or (isinstance(path[-1], int) and path[-2] in LITERAL_FIELDS | TIED_FIELDS))


def test_every_value_of_the_catalog_enters_the_version() -> None:
    dump = CATALOG.model_dump(mode="json")
    before = CATALOG.version()
    fixed: list[Path_] = []
    for path in _leaves(dump):
        data = copy.deepcopy(dump)
        parent, key = _at(data, path)
        parent[key] = _changed(parent[key])
        try:
            changed = Catalog.model_validate_json(json.dumps(data))
        except ValidationError:
            fixed.append(path)
            continue
        assert changed.version() != before, path
    assert fixed and all(_literal(path) for path in fixed), fixed
    for path in _lists(dump):
        data = copy.deepcopy(dump)
        parent, key = _at(data, path) if path else (None, None)
        if parent is None or not parent[key]:
            continue
        parent[key] = parent[key][:-1]
        try:
            shorter = Catalog.model_validate_json(json.dumps(data))
        except ValidationError:
            continue  # a table the catalog needs, such as the numerals of one type
        assert shorter.version() != before, path


def test_the_terms_a_part_renders_enter_the_version(monkeypatch: pytest.MonkeyPatch) -> None:
    before = CATALOG.version()
    monkeypatch.setattr(catalog, "_set_text", lambda members: ("(∅)" if not members else "{…}", str(len(members))))
    assert CATALOG.version() != before
    monkeypatch.undo()
    monkeypatch.setattr(catalog, "_element", lambda term, size: catalog.Choice(f"({term})", term, size=size))
    assert CATALOG.version() != before
    monkeypatch.undo()
    monkeypatch.setattr(catalog, "_integer_of_size", lambda size: size)
    assert CATALOG.version() != before


@pytest.mark.parametrize("derivation", ["_tables", "_exceptions", "_expressions", "_predicate", "_graphs",
                                        "_inductive", "_sets", "_form", "_polynomials"])
def test_every_derivation_enters_the_version(monkeypatch: pytest.MonkeyPatch, derivation: str) -> None:
    """A derivation that gave other terms would change the version: the probe's types exercise each."""
    before = CATALOG.version()
    original = getattr(catalog, derivation)

    def other(*args: object) -> catalog.Generator | None:
        made = original(*args)
        if made is None:
            return None
        return catalog.Generator(lambda s: tuple(catalog.Choice(f"({c.term})", c.key, size=c.size)
                                                 for c in made.layer(s)), made.largest, made.count)

    monkeypatch.setattr(catalog, derivation, other)
    assert CATALOG.version() != before


def test_topology_eligibility_enters_the_version(monkeypatch: pytest.MonkeyPatch) -> None:
    before = CATALOG.version()
    eligible = catalog._topology_binders
    monkeypatch.setattr(catalog, "_topology_binders", lambda sig, part, solved: eligible(sig, part, {}))
    assert CATALOG.version() != before


def test_every_part_has_examples_or_a_probe_type_that_uses_it() -> None:
    parts = list(CATALOG.parts())
    tables = {catalog.PoolType, catalog.Numbers, catalog.FinElements, catalog.Propositions, catalog.Topologies}
    parameters = {catalog.Subsets, catalog.Tables, catalog.Exceptions, catalog.Expressions, catalog.Constructors,
                  catalog.Structures, catalog.Ties, catalog.Exploration, catalog.Polynomials}
    assert {type(p) for p in parts} == tables | parameters
    assert all(part.examples(CATALOG.probe) for part in parts if type(part) in tables)
    assert all(CATALOG.derived_examples())


def _no_defaults(arguments: ast.arguments) -> bool:
    return not arguments.defaults and not any(arguments.kw_defaults)


def test_the_catalog_has_no_table_or_parameter_outside_catalog() -> None:
    """A table or a parameter is a field of a part, or a value `_catalog` writes into one.

    So a module constant, a class attribute, a default argument or a float literal
    in a generator is an error: `version()` would not see it."""
    tree = ast.parse(SOURCE.read_text())
    for node in tree.body:
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            assert [t.id for t in targets if isinstance(t, ast.Name)] == ["CATALOG"], ast.unparse(node)
        elif isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, ast.Assign):
                    assert ast.unparse(item).startswith("model_config = "), f"{node.name}: {ast.unparse(item)}"
                elif isinstance(item, ast.AnnAssign):
                    assert item.value is None, f"{node.name}: {ast.unparse(item)}"
                elif isinstance(item, ast.FunctionDef):
                    assert _no_defaults(item.args), f"{node.name}.{item.name}"
        elif isinstance(node, ast.FunctionDef):
            assert _no_defaults(node.args), node.name
            if node.name != "_catalog":
                floats = [c.value for c in ast.walk(node) if isinstance(c, ast.Constant) and isinstance(c.value, float)]
                assert not floats, node.name
    methods = [f for c in tree.body if isinstance(c, ast.ClassDef) for f in c.body if isinstance(f, ast.FunctionDef)]
    assert not [c.value for f in methods for c in ast.walk(f) if isinstance(c, ast.Constant) and isinstance(c.value, float)]


def test_every_part_is_a_frozen_model_that_dumps_all_it_holds() -> None:
    for part in [CATALOG, CATALOG.probe, *CATALOG.parts()]:
        model = type(part)
        assert model.model_config.get("frozen") and model.model_config.get("extra") == "forbid", model
        assert not model.__private_attributes__, model
        assert not any(field.exclude for field in model.model_fields.values()), model


def test_moving_the_module_keeps_the_version(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    text = SOURCE.read_text().replace("from ..kernel.", "from refuto.kernel.")
    moved = tmp_path / "elsewhere.py"
    moved.write_text(f"# Moved and reformatted.\n\n\n{text}\n\n# The end.\n")
    spec = importlib.util.spec_from_file_location("elsewhere", moved)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    monkeypatch.setitem(sys.modules, "elsewhere", module)
    spec.loader.exec_module(module)
    assert module.version() == catalog.version()


def test_the_version_does_not_depend_on_the_hash_seed() -> None:
    code = "from refuto.search import catalog; print(catalog.version())"
    for seed in ("0", "1"):
        out = subprocess.run([sys.executable, "-c", code], env={**os.environ, "PYTHONHASHSEED": seed},
                             capture_output=True, text=True, check=True).stdout.strip()
        assert out == catalog.version()
