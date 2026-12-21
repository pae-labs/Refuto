"""Line-level Lean source helpers for guarded edits.

The `mutate` script finds a declaration head, tells code from comments and locates a term body after
`:=` with these. `published_guards` (step 3, separation direction) takes the body's start from Lean and
shares only the guard values and the sed program that puts an `if p = v then True/False else` guard in
front of it.
"""
import re
import subprocess
from pathlib import Path

# The head of a declaration at the start of a line: its keyword (group 1) and its name (group 2).
DECL_HEAD: re.Pattern[str] = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|partial|unsafe)\s+)*"
    r"(def|theorem|lemma|abbrev|structure|class|inductive|instance|opaque|irreducible_def)\s+"
    r"([^\s:({\[]+)")
GUARD_VALUES: tuple[int, ...] = (0, 1, 2, 3)  # the values a guard may take, smallest first
GUARDS_PER_PARAMETER: int = 2  # values per parameter, of those no source applies the predicate to


def comment_scan(lines: list[str]) -> tuple[list[bool], list[int]]:
    """For every line: whether it is wholly a comment (a line comment or inside
    /- -/), and the column where its code ends (a trailing `--` comment or an
    opening `/-` starts there)."""
    mask: list[bool] = []
    code_end: list[int] = []
    depth = 0
    for line in lines:
        stripped = line.strip()
        start_depth = depth
        end: int | None = None
        i = 0
        while i < len(line):
            two = line[i:i + 2]
            if two == "/-":
                if depth == 0 and end is None:
                    end = i
                depth += 1
                i += 2
            elif two == "-/" and depth > 0:
                depth -= 1
                i += 2
            elif two == "--" and depth == 0:
                if end is None:
                    end = i
                break
            else:
                i += 1
        whole = start_depth > 0 or stripped.startswith("--") or stripped.startswith("/-")
        mask.append(whole)
        code_end.append(0 if whole else len(line) if end is None else end)
    return mask, code_end


def comment_mask(lines: list[str]) -> list[bool]:
    """True for every line that is wholly a comment (line comment or inside /- -/)."""
    return comment_scan(lines)[0]


def sed_escape_pattern(text: str) -> str:
    return re.sub(r"([\\/.*\[\]^$&])", r"\\\1", text)


def sed_escape_replacement(text: str) -> str:
    return re.sub(r"([\\/&])", r"\\\1", text)


def unique_context(lines: list[str], row: int, a: int, b: int) -> tuple[int, int] | None:
    """Widen line[a:b] until it occurs exactly once in the file; return (start, end)."""
    line = lines[row]
    start, end = a, b
    while True:
        piece = line[start:end]
        total = sum(other.count(piece) for other in lines) if piece else 2
        if piece and total == 1:
            return start, end
        if start == 0 and end == len(line):
            return None
        if start > 0:
            start -= 1
        if end < len(line):
            end += 1


def guard_insertion(lines: list[str], start: int, end: int, code_end: list[int]) -> tuple[int, int] | None:
    """Start of a term body after the outer `:=`, ignoring defaults in binder groups and comments."""
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄", "⟨": "⟩", "«": "»"}
    stack: list[str] = []
    escaped = False
    for row in range(start, end + 1):
        code = lines[row][:code_end[row]]
        if not stack and code.lstrip().startswith(("|", "where")):
            return None
        for col, ch in enumerate(code):
            if stack and stack[-1] == '"':
                if ch == '"' and not escaped:
                    stack.pop()
                escaped = ch == "\\" and not escaped
            elif stack and stack[-1] == "»":
                if ch == "»":
                    stack.pop()
            elif stack and stack[-1] == ch:
                stack.pop()
            elif ch in pairs or ch == '"':
                stack.append(pairs.get(ch, ch))
            elif not stack and ch == ":" and code.startswith(":=", col):
                break
        else:
            continue
        rest = code[col + 2:]
        if rest.strip():
            at = row, col + 2 + (len(rest) - len(rest.lstrip()))
        else:
            nxt = next((r for r in range(row + 1, end + 1) if lines[r][:code_end[r]].strip()), None)
            if nxt is None:
                return None
            at = nxt, len(lines[nxt]) - len(lines[nxt].lstrip())
        body = lines[at[0]][at[1]:]
        if body.startswith(("|", "by", "where", "fun", "match")):
            return None
        return at
    return None


def guard_program(path: Path, lines: list[str], row: int, col: int, parameter: str, value: int,
                  accept: bool) -> str | None:
    """Produce a line edit only if sed changes exactly the intended body."""
    ctx = unique_context(lines, row, col, col)
    if ctx is None:
        return None
    start, end = ctx
    line = lines[row]
    word = "True" if accept else "False"
    prefix = f"if {parameter} = {value} then {word} else "
    program = (f"s/{sed_escape_pattern(line[start:end])}/"
               f"{sed_escape_replacement(line[start:col] + prefix + line[col:end])}/")
    result = subprocess.run(["sed", "-e", program, str(path)], capture_output=True, text=True, encoding="utf-8")
    if result.returncode != 0:
        raise RuntimeError(f"guard sed failed for {path} (exit {result.returncode}): {result.stderr.strip()}")
    changed = line[:col] + prefix + line[col:]
    return program if result.stdout.split("\n") == [*lines[:row], changed, *lines[row + 1:]] else None
