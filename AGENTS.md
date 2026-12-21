# Agent Instructions

## Development

- Use `typer` for CLIs.
- Do not use regular expressions in project code (unless necessary), schemas, or tests. Prefer framework validation and explicit structured data; identifiers are nonempty opaque strings. If necessary, use existing parser generator framework with syntax defined.
- Use f-strings for string interpolation.
- Fully and well type all functions with input/return type hints; type global constants.
  - Prefer `TypedDict`, `Literal`, `Protocol`, `TypeVar` from `typing` when appropriate.
  - Give `Literal` type aliases descriptive names; never touch `__args__` (use `typing.get_args()`).
  - Compose fuzzer strategies as functions or small, consumer-defined `Protocol`s. Implementations need not inherit from a common base; use an ABC only when nominal membership matters.
  - Keep fuzzer failures visible. Treat expected search outcomes (e.g. an inapplicable tactic or an exhausted budget) as data. Let unexpected runner, parser, and I/O failures propagate; do not catch `Exception` to skip a candidate or report a miss.
- Check the library's built-in typing support before writing your own
  parser, validator, or `cast`. If the annotation carries the constraint
  (e.g. a `Literal` alias on a `typer.Option`), most modern libraries
  already enforce it and generate matching help/error output — a hand-rolled
  `_parse_x` + `cast` is dead code. Confirm with a 5-line REPL check
  against the pinned version; don't assume the feature is missing.
- Always use Pydantic (`BaseModel`) for data models — including on-disk records, config, and any structure that crosses a serialization boundary. Reserve `TypedDict` for internal-only shapes that never need runtime validation.
- Use `plans/` for planning notes; promote to `docs/` after implementation and delete the plan.
- Use semantic commit messages for both commits and PR titles.
- Render Answer Me With HTML pages in the `paper` theme and `light` mode. Save them under `docs/pages/`.

## Task tracking: issues, not a file
Open follow-up work lives in GitHub issues. There is no `TODOS.md` and no other
in-repo backlog file; do not create one.
- When a change defers something actionable, open an issue (`gh issue create`)
  and reference it from the PR. A deferral recorded only in a commit message or
  a code comment is not tracked.
- An issue states the work, why it matters, and what it costs — especially when
  the cost is a corpus regeneration or a freeze-tag bump, which must be budgeted
  rather than discovered.
- Issues track *work*; `docs/` describes the current design and contracts by
  subject. Fold frozen contracts and settled designs into the relevant subject
  document as present-tense statements; do not create milestone, review-record
  or standalone decision files. Decision history, rejected alternatives and
  dated status notes stay out of `docs/` (they live in Git history);
  keep at most the one-line rationale or counterexample that explains a property.
- `plans/` holds only living research documents and implementation plans whose
  work has **not** landed; a plan that is executed gets deleted, with anything
  durable moved into `docs/` first. A partially executed plan stays, carrying a
  status banner saying which tasks remain.
