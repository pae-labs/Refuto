"""Read Lean's `#print axioms` reports and the kernel query, as scripts/stage0.sh does.

A candidate counts as a refutation only if Lean printed exactly one axiom report
for it, every axiom is one of the three standard ones, and the kernel accepted
it. A proof that fails is closed with `sorry` (the report shows `sorryAx`),
also when it fails by running into a recursion or heartbeat limit. A candidate
whose statement does not elaborate, or whose Lean process was killed, reports no
axioms at all and never reaches the kernel, which the kernel query tells.
"""
from __future__ import annotations

from typing import Literal

Status = Literal["refuted", "not-refuted", "error"]
ALLOWED: frozenset[str] = frozenset({"propext", "Quot.sound", "Classical.choice"})
# Starts every line of the kernel query, which is the last command of a batch file.
KERNEL_REPORT: str = "refuto.kernel\t"


def print_order(axioms: tuple[str, ...]) -> tuple[str, ...]:
    """`axioms` in the order `#print axioms` lists them: Lean's `Name.lt`, which orders a name with fewer
    components first and otherwise compares components from the root (`propext, Classical.choice, Quot.sound`)."""
    return tuple(sorted(axioms, key=lambda name: (len(name.split(".")), name.split("."))))


def axioms_of(output: str, decl: str) -> list[str] | None:
    """The axioms reported for `decl`, or None unless there is exactly one report."""
    dep = f"'{decl}' depends on axioms:"
    none = f"'{decl}' does not depend on any axioms"
    found, collecting, buf, result = 0, False, "", []
    for line in output.splitlines():
        if collecting:
            buf += " " + line
        elif dep in line:
            found += 1
            buf, collecting = line.split(dep, 1)[1], True
        elif none in line:
            found += 1
            continue
        else:
            continue
        if "]" in buf:  # the list may wrap over several lines
            collecting = False
            inner = buf.split("[", 1)[1].split("]", 1)[0]
            result = [a.strip() for a in inner.split(",") if a.strip()]
    if found != 1 or collecting:
        return None
    return result


def kernel_query(decls: list[str], *, by: str = "refuto") -> str:
    """Lean text that prints, for each declaration, whether the kernel has it.

    Needs `import Lean` and a non-empty list. `by` names the writer in the banner comment; runs before #91 wrote
    `refuto.fuzz`, and their certificates are rebuilt byte for byte."""
    names = ", ".join(f'"{d}"' for d in decls)
    return (
        f"\n-- ==== added by {by}: which declarations the kernel accepted ====\n"
        "open Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n"
        f"  for text in [{names}] do\n"
        '    IO.println s!"refuto.kernel\\t{text}\\t{(env.toKernelEnv.find? text.toName).isSome}"\n'
    )


def in_kernel(output: str, decl: str) -> bool:
    return output.splitlines().count(f"{KERNEL_REPORT}{decl}\ttrue") == 1


def verdict(output: str, decl: str) -> tuple[Status, str]:
    """`refuted`, `not-refuted` or `error`, with a short detail."""
    axioms = axioms_of(output, decl)
    if axioms is None:
        return "error", "no single axiom report"
    if "sorryAx" in axioms:
        return "not-refuted", "closed with sorry"
    bad = [a for a in axioms if a not in ALLOWED]
    if bad:
        return "error", "disallowed axioms: " + " ".join(bad)
    if not in_kernel(output, decl):
        return "error", "not accepted by the kernel"
    return "refuted", " ".join(axioms) or "none"
