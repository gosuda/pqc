#!/usr/bin/env python3
"""Enforce the 4-Rule Lean 4 Non-Vacuity Contract across spec/lean4/.

Rules enforced:
  Rule 1 (Independent Spec Hygiene):
    Every non-GoModel, non-Refinement spec file under spec/lean4/Spec/**/*.lean
    (excluding top-level GoModel.lean, VerifyGoModels.lean, Main.lean, and
    Export*.lean) must not directly or transitively import Spec.GoModel or
    Spec.GoModel.*.

  Rule 2 (Refinement Bidirectional Coupling):
    Every file under spec/lean4/Spec/Refinement/**/*.lean must import at least
    one Spec.GoModel.* unit module (excluding Spec.GoModel.Runtime) AND at
    least one independent Spec.* module. Every non-private theorem/lemma in
    Spec/Refinement/**/*.lean must reference at least one symbol from imported
    Spec.GoModel.* unit modules AND at least one symbol from imported
    independent Spec.* modules in its signature (excluding its own name).

  Rule 3 (Anti-Trivial Proof Ban & Soundness Token Ban):
    In Spec/Refinement/**/*.lean, no non-private theorem/lemma may have a
    trivial proof (`rfl`, `Eq.refl ...`, `by rfl`, `by exact rfl`, `by trivial`,
    `by simp`, `by simp only`, `by simp_all`, `by simpa`, single-tactic
    `by simp ... [...]` with options/flags, bullet/brace/paren wrappers around
    trivial tactics, or equation-compiler pattern matches whose branches are all
    trivial).
    Across scanned spec/lean4/Spec/**/*.lean files (after stripping line `--`
    and nested `/- ... -/` comments and string/char literals), reject `sorry`,
    `partial`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`,
    `opaque`, `admit`, `ofReduceBool`, `reduceBool`, `trustCompiler`,
    `addDecl`, `axiomDecl`, and `import Lean` / `import Lean.*`, and require
    every non-private theorem/lemma to have a matching `#print axioms`
    directive.

  Rule 4 (Coverage & Lakefile Hygiene):
    Parse verify/go2lean.yml (stdlib only) to extract every unit module
    (e.g., Spec.GoModel.MLKEM) and verify every unit is referenced in the
    signature of at least one non-private theorem in
    spec/lean4/Spec/Refinement/**/*.lean (unless --skip-coverage or
    --specs-only). When --require-refinement-lib is passed, verify
    spec/lean4/lakefile.lean declares a Refinement library target.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

RULE1_EXCLUDED_FILES = {"GoModel.lean", "VerifyGoModels.lean", "Main.lean"}
FORBIDDEN_TOKENS = (
    "sorry",
    "partial",
    "axiom",
    "native_decide",
    "unsafe",
    "extern",
    "implemented_by",
    "opaque",
    "admit",
    "ofReduceBool",
    "reduceBool",
    "trustCompiler",
    "addDecl",
    "axiomDecl",
)
FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b"
)
IDENT_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_'])[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
IMPORT_RE = re.compile(
    r"^\s*import\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b"
)
PRINT_AXIOMS_RE = re.compile(
    r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b"
)
NAMESPACE_RE = re.compile(
    r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b"
)
SECTION_RE = re.compile(
    r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*))?\s*$"
)
END_RE = re.compile(
    r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*))?\s*$"
)
OPEN_RE = re.compile(r"^\s*open\s+(?:scoped\s+)?(.+)$")

UNCONDITIONAL_BOUNDARY_RE = re.compile(
    r"^\s*(?:"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|constant|example)\b"
    r"|namespace\b|section\b|end\b|variable\b|universe\b"
    r"|attribute\b|import\b|#print\b|#check\b|#eval\b|#reduce\b"
    r")"
)
SCOPED_CMD_BOUNDARY_RE = re.compile(r"^\s*(?:open|set_option)\b")

THEOREM_DECL_RE = re.compile(
    r"^\s*(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?P<kw>theorem|lemma)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b"
)

ANY_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|constant)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b"
)


@dataclass
class Violation:
    rule: str
    file: str
    line: int
    message: str

    def to_dict(self) -> Dict[str, object]:
        return {
            "rule": self.rule,
            "file": self.file,
            "line": self.line,
            "message": self.message,
        }


@dataclass
class TheoremDecl:
    name: str
    qualified_name: str
    namespace: Tuple[str, ...]
    opened: Tuple[str, ...]
    is_private: bool
    line: int
    full_text: str
    signature: str
    proof_body: Optional[str]
    match_arms: Tuple[str, ...] = ()


@dataclass
class ParsedLeanFile:
    path: Path
    imports: List[Tuple[int, str]]
    theorems: List[TheoremDecl]
    printed_axioms: Set[str]
    declared_public: Dict[str, Set[str]]  # namespace -> set of short names
    all_public_qualified: Set[str]
    code_no_comments: str
    code_no_comments_no_strings: str


_OUTSIDE_RE = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
_BLOCK_RE = re.compile(r"/-|-/")
_CHAR_LIT_RE = re.compile(r"(?<![A-Za-z0-9_'])'(?:\\[^\n]|[^'\\\n])'")


def _blank_preserving_newlines(seg: str) -> str:
    return re.sub(r"[^\n]", " ", seg)


def strip_lean_comments(text: str, strip_strings: bool = False) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments.

    Preserves all newline characters so line numbers remain identical.
    When strip_strings is True, also blanks string and char literal contents
    so keywords inside literals never trigger false positives.
    """
    out: List[str] = []
    pos = 0
    block_depth = 0
    n = len(text)

    while pos < n:
        if block_depth > 0:
            m = _BLOCK_RE.search(text, pos)
            if m is None:
                out.append(_blank_preserving_newlines(text[pos:]))
                break
            start, end = m.span()
            if start > pos:
                out.append(_blank_preserving_newlines(text[pos:start]))
            if m.group(0) == "/-":
                block_depth += 1
            else:
                block_depth -= 1
            out.append("  ")
            pos = end
            continue

        m = _OUTSIDE_RE.search(text, pos)
        if m is None:
            tail = text[pos:]
            out.append(
                _CHAR_LIT_RE.sub(lambda cm: " " * len(cm.group(0)), tail)
                if strip_strings
                else tail
            )
            break

        start, end = m.span()
        if start > pos:
            seg = text[pos:start]
            if strip_strings:
                seg = _CHAR_LIT_RE.sub(lambda cm: " " * len(cm.group(0)), seg)
            out.append(seg)

        tok = m.group(0)
        if tok == "/-":
            block_depth = 1
            out.append("  ")
        elif tok.startswith("--"):
            out.append(" " * len(tok))
        else:
            out.append(_blank_preserving_newlines(tok) if strip_strings else tok)
        pos = end

    return "".join(out)


def is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _is_single_pipe(text: str, idx: int) -> bool:
    if text[idx] != "|":
        return False
    prev = text[idx - 1] if idx > 0 else ""
    nxt = text[idx + 1] if idx + 1 < len(text) else ""
    return prev not in ("|", "<") and nxt not in ("|", ">", "-")


def _line_indent_before(text: str, idx: int) -> Optional[int]:
    """If only horizontal whitespace precedes idx on its line, return its width."""
    nl = text.rfind("\n", 0, idx)
    prefix = text[nl + 1 : idx]
    if prefix.strip(" \t") != "":
        return None
    return len(prefix.expandtabs(4))


def _extract_equation_arms(arm_region: str, first_arm_indent: Optional[int]) -> Tuple[str, ...]:
    """Split a top-level equation-compiler match region into branch bodies after `=>`."""
    arms: List[str] = []
    n = len(arm_region)
    depth = 0
    in_nested_with = False
    seen_arrow = False
    arm_start = 0
    i = 0

    while i < n:
        ch = arm_region[i]
        if ch in "([{⟨":
            depth += 1
            i += 1
            continue
        if ch in ")]}⟩":
            if depth > 0:
                depth -= 1
            i += 1
            continue

        if depth == 0:
            if i > arm_start and _is_single_pipe(arm_region, i):
                col = _line_indent_before(arm_region, i)
                is_top_arm = False
                if not in_nested_with:
                    is_top_arm = True
                elif first_arm_indent is not None and col is not None and col <= first_arm_indent:
                    is_top_arm = True
                if is_top_arm:
                    arms.append(arm_region[arm_start:i])
                    arm_start = i
                    in_nested_with = False
                    seen_arrow = False
                    i += 1
                    continue

            if ch == "=" and i + 1 < n and arm_region[i + 1] == ">":
                seen_arrow = True
                i += 2
                continue

            if seen_arrow and (ch.isalpha() or ch == "_"):
                j = i + 1
                while j < n and is_ident_char(arm_region[j]):
                    j += 1
                if arm_region[i:j] == "with":
                    in_nested_with = True
                i = j
                continue

        i += 1

    if arm_start < n:
        arms.append(arm_region[arm_start:])

    bodies: List[str] = []
    for arm in arms:
        d = 0
        arrow_pos = -1
        for k in range(len(arm)):
            c = arm[k]
            if c in "([{⟨":
                d += 1
            elif c in ")]}⟩":
                if d > 0:
                    d -= 1
            elif d == 0 and c == "=" and k + 1 < len(arm) and arm[k + 1] == ">":
                arrow_pos = k
                break
        if arrow_pos != -1:
            bodies.append(arm[arrow_pos + 2 :].strip())
    return tuple(bodies)


def split_theorem_signature_and_proof(
    decl_text: str,
) -> Tuple[str, Optional[str], Tuple[str, ...]]:
    """Split a Lean theorem/lemma declaration into (signature, proof_body, match_arms).

    Handles `let x := ...` and `have x := ...` inside theorem types by tracking
    bracket depth and pending `let`/`have` bindings at depth 0.
    For equation-compiler theorems without `:=`, separates the signature before
    the first top-level `| ... => ...` arm and returns `(signature, None, arms)`.
    """
    m = THEOREM_DECL_RE.match(decl_text)
    pos = m.end() if m else 0
    n = len(decl_text)

    depth = 0
    pending_let = 0
    first_colon = -1
    first_pipe = -1
    i = pos
    while i < n:
        ch = decl_text[i]
        nxt = decl_text[i + 1] if i + 1 < n else ""

        if ch in "([{⟨":
            depth += 1
            i += 1
            continue
        if ch in ")]}⟩":
            if depth > 0:
                depth -= 1
            i += 1
            continue

        if depth == 0:
            if ch == ":" and nxt == "=":
                if pending_let > 0:
                    pending_let -= 1
                    i += 2
                    continue
                return decl_text[:i], decl_text[i + 2 :], ()

            if ch == ":" and nxt not in (":", "=") and first_colon == -1:
                first_colon = i

            if first_colon != -1 and first_pipe == -1 and _is_single_pipe(decl_text, i):
                first_pipe = i

            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < n and is_ident_char(decl_text[j]):
                    j += 1
                word = decl_text[i:j]
                if word in ("let", "have"):
                    pending_let += 1
                i = j
                continue

        i += 1

    if first_pipe != -1:
        arm_indent = _line_indent_before(decl_text, first_pipe)
        arms = _extract_equation_arms(decl_text[first_pipe:], arm_indent)
        if arms:
            return decl_text[:first_pipe], None, arms

    return decl_text, None, ()


def _unwrap_outer_delims(s: str) -> str:
    """Strip balanced outer `(...)` or `{...}` wrapping the entire expression."""
    s = s.strip()
    while len(s) >= 2 and (
        (s[0] == "(" and s[-1] == ")") or (s[0] == "{" and s[-1] == "}")
    ):
        open_ch, close_ch = s[0], s[-1]
        depth = 0
        matches_end = False
        for idx, ch in enumerate(s):
            if ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0:
                    matches_end = idx == len(s) - 1
                    break
        if matches_end:
            s = s[1:-1].strip()
        else:
            break
    return s


def _consume_balanced(text: str, open_ch: str, close_ch: str) -> Optional[Tuple[str, str]]:
    if not text.startswith(open_ch):
        return None
    depth = 0
    for idx, ch in enumerate(text):
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[: idx + 1], text[idx + 1 :]
    return None


def _has_top_level_chaining(text: str) -> bool:
    """Return True if text contains `;`, `<;>`, `|>`, or `▸` at bracket depth 0."""
    depth = 0
    n = len(text)
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if ch in (";", "▸"):
                return True
            if ch == "|" and i + 1 < n and text[i + 1] == ">":
                return True
            if ch == "<" and text[i : i + 3] == "<;>":
                return True
    return False


def _is_trivial_term_expr(expr: str) -> Optional[str]:
    """Return a reason string if expr is a trivial term-mode proof (`rfl`, `Eq.refl ...`, `trivial`)."""
    unwrapped = _unwrap_outer_delims(expr.strip().rstrip(";").strip())
    compact = re.sub(r"\s+", " ", unwrapped)
    if not compact:
        return None

    if compact == "rfl":
        return "entire proof is `rfl`"
    if re.match(r"^@rfl(?![A-Za-z0-9_'])", compact) and not _has_top_level_chaining(compact):
        return "entire proof is `@rfl`"
    if re.match(r"^@?Eq\.refl(?![A-Za-z0-9_'])", compact) and not _has_top_level_chaining(compact):
        return "entire proof is `Eq.refl ...`"
    if compact == "trivial":
        return "entire proof is `trivial`"
    return None


def _is_simp_at_only(tail: str) -> bool:
    """Return True if tail consists solely of a single-line Lean `at h1 h2 ...` / `at *` clause."""
    tail = tail.rstrip(";").strip()
    if "\n" in tail:
        return False
    m = re.match(r"^at(?![A-Za-z0-9_'])", tail)
    if not m:
        return False
    locs = tail[m.end() :].strip()
    if not locs:
        return False
    for tok in locs.split():
        if tok in ("*", "⊢", "|-"):
            continue
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
            return False
    return True


def _consume_simp_options(s: str) -> str:
    """Consume Lean 4 simp config flags (`+arith`, `-zeta`, `(config := ...)`, `(discharger := ...)`)."""
    while True:
        m_flag = re.match(r"^[+-][A-Za-z_][A-Za-z0-9_']*", s)
        if m_flag:
            s = s[m_flag.end() :].lstrip()
            continue
        if s.startswith("("):
            res = _consume_balanced(s, "(", ")")
            if res is not None:
                s = res[1].lstrip()
                continue
        break
    return s


def _match_trivial_simp_tactic(tactic: str) -> Optional[str]:
    """Return a reason string if tactic is a single trivial `simp`/`simp only`/`simp_all`/`simpa`."""
    m = re.match(r"^(simp_all|simpa|simp)(!)?(?![A-Za-z0-9_'])", tactic)
    if not m:
        return None
    head = m.group(1)
    rest = _consume_simp_options(tactic[m.end() :].lstrip())

    is_only = False
    m_only = re.match(r"^only(?![A-Za-z0-9_'])", rest)
    if m_only:
        is_only = True
        rest = _consume_simp_options(rest[m_only.end() :].lstrip())

    has_list = False
    if rest.startswith("["):
        res = _consume_balanced(rest, "[", "]")
        if res is None:
            return None
        has_list = True
        rest = res[1]

    label = f"by {head}{' only' if is_only else ''}{' [...]' if has_list else ''}"
    tail_stripped = rest.strip().rstrip(";").strip()
    if tail_stripped == "":
        return f"entire proof is single-tactic `{label}`"
    if _is_simp_at_only(tail_stripped):
        return f"entire proof is single-tactic `{label}`"
    if head == "simpa":
        m_using = re.match(r"^using(?![A-Za-z0-9_'])", tail_stripped)
        if m_using:
            uarg = tail_stripped[m_using.end() :].strip()
            if uarg and "\n" not in uarg and not _has_top_level_chaining(uarg):
                return f"entire proof is single-tactic `{label} using ...`"
    return None


def _unwrap_tactic_wrappers(tactic: str) -> str:
    """Iteratively strip bullet (`·`, `.`), brace (`{ ... }`), and paren (`( ... )`) wrappers."""
    while True:
        prev = tactic
        tactic = tactic.rstrip(";").strip()
        tactic = _unwrap_outer_delims(tactic)
        if tactic.startswith("·"):
            tactic = tactic[1:].strip()
        elif tactic.startswith(".") and (len(tactic) == 1 or tactic[1].isspace()):
            tactic = tactic[1:].strip()
        if tactic == prev:
            break
    return tactic


def is_trivial_proof_expr(proof_expr: Optional[str]) -> Optional[str]:
    """Return a reason string if proof_expr is a banned trivial proof, else None."""
    if proof_expr is None:
        return None
    stripped = proof_expr.strip()
    if not stripped:
        return None

    term_reason = _is_trivial_term_expr(stripped)
    if term_reason is not None:
        return term_reason

    unwrapped = _unwrap_outer_delims(stripped.rstrip(";").strip())
    m_by = re.match(r"^by(?![A-Za-z0-9_'])", unwrapped)
    if not m_by:
        return None

    tactic = _unwrap_tactic_wrappers(unwrapped[m_by.end() :].strip())
    if not tactic:
        return None

    if tactic == "rfl":
        return "entire proof is `by rfl`"
    if tactic == "trivial":
        return "entire proof is `by trivial`"

    m_exact = re.match(r"^exact(?![A-Za-z0-9_'])", tactic)
    if m_exact:
        arg = tactic[m_exact.end() :].strip()
        if _is_trivial_term_expr(arg) is not None:
            return f"entire proof is `by exact {re.sub(r'\\s+', ' ', _unwrap_outer_delims(arg))}`"

    return _match_trivial_simp_tactic(tactic)


def is_trivial_refinement_proof(
    proof_body: Optional[str],
    match_arms: Sequence[str] = (),
) -> Optional[str]:
    """Return a reason string if a refinement theorem proof is banned by Rule 3a, else None."""
    if proof_body is not None:
        return is_trivial_proof_expr(proof_body)
    if match_arms:
        reasons = [is_trivial_proof_expr(arm) for arm in match_arms]
        if all(r is not None for r in reasons):
            return f"all {len(match_arms)} equation-compiler branch proof(s) are trivial ({reasons[0]})"
    return None


def parse_open_namespaces(rest: str) -> List[str]:
    """Extract opened namespace names from an `open ...` command line."""
    # Ignore scoped inline `open Foo in ...` for scope-wide tracking.
    if re.search(r"\bin\b", rest):
        return []
    # Strip `hiding (...)`, `renaming (...)`, and explicit `(a b)` lists.
    cleaned = re.sub(r"\([^)]*\)", " ", rest)
    cleaned = re.split(r"\b(?:hiding|renaming)\b", cleaned, maxsplit=1)[0]
    namespaces: List[str] = []
    for tok in cleaned.split():
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", tok):
            namespaces.append(tok)
    return namespaces


def _is_declaration_boundary(line: str, decl_indent: int) -> bool:
    """Return True if line begins a new Lean declaration or command outside the current theorem."""
    stripped = line.lstrip(" \t")
    if not stripped:
        return False
    if UNCONDITIONAL_BOUNDARY_RE.match(stripped):
        return True
    if SCOPED_CMD_BOUNDARY_RE.match(stripped):
        if not re.search(r"\bin\b", stripped):
            return True
        line_indent = len(line.expandtabs(4)) - len(line.expandtabs(4).lstrip(" "))
        if line_indent <= decl_indent:
            return True
    return False


def parse_lean_file(path: Path) -> ParsedLeanFile:
    raw = path.read_text(encoding="utf-8")
    no_comments = strip_lean_comments(raw, strip_strings=False)
    no_comments_no_strings = strip_lean_comments(raw, strip_strings=True)
    lines = no_comments.splitlines()
    lines_ns = no_comments_no_strings.splitlines()

    imports: List[Tuple[int, str]] = []
    printed_axioms: Set[str] = set()
    declared_public: Dict[str, Set[str]] = {}
    all_public_qualified: Set[str] = set()
    theorems: List[TheoremDecl] = []

    # Scope stack entries: (kind, parts, opened_in_scope)
    # kind is "namespace" or "section".
    scope_stack: List[Tuple[str, List[str], List[str]]] = []
    root_opened: List[str] = []

    def current_ns() -> Tuple[str, ...]:
        parts: List[str] = []
        for kind, segs, _ in scope_stack:
            if kind == "namespace":
                parts.extend(segs)
        return tuple(parts)

    def current_opened() -> Tuple[str, ...]:
        res: List[str] = list(root_opened)
        for _, _, ops in scope_stack:
            res.extend(ops)
        return tuple(res)

    def record_public_decl(short_name: str, ns: Tuple[str, ...]) -> None:
        ns_str = ".".join(ns)
        declared_public.setdefault(ns_str, set()).add(short_name)
        qual = f"{ns_str}.{short_name}" if ns_str else short_name
        all_public_qualified.add(qual)

    n_lines = len(lines)
    idx = 0
    while idx < n_lines:
        line = lines[idx]
        line_no = idx + 1

        m_imp = IMPORT_RE.match(line)
        if m_imp:
            imports.append((line_no, m_imp.group(1)))
            idx += 1
            continue

        m_pa = PRINT_AXIOMS_RE.match(line)
        if m_pa:
            sym = m_pa.group(1)
            printed_axioms.add(sym)
            ns = current_ns()
            if ns:
                printed_axioms.add(".".join(ns) + "." + sym)
            idx += 1
            continue

        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            segs = m_ns.group(1).split(".")
            scope_stack.append(("namespace", segs, []))
            idx += 1
            continue

        m_sec = SECTION_RE.match(line)
        if m_sec:
            segs = m_sec.group(1).split(".") if m_sec.group(1) else []
            scope_stack.append(("section", segs, []))
            idx += 1
            continue

        m_end = END_RE.match(line)
        if m_end:
            target = m_end.group(1)
            if scope_stack:
                if target:
                    t_segs = target.split(".")
                    while scope_stack:
                        kind, segs, ops = scope_stack.pop()
                        if segs == t_segs:
                            break
                        if kind == "namespace" and len(segs) > len(t_segs) and segs[-len(t_segs) :] == t_segs:
                            scope_stack.append((kind, segs[: -len(t_segs)], ops))
                            break
                else:
                    scope_stack.pop()
            idx += 1
            continue

        m_open = OPEN_RE.match(line)
        if m_open:
            ops = parse_open_namespaces(m_open.group(1))
            if scope_stack:
                scope_stack[-1][2].extend(ops)
            else:
                root_opened.extend(ops)
            idx += 1
            continue

        m_thm = THEOREM_DECL_RE.match(line)
        if m_thm:
            mods = m_thm.group("mods").split()
            is_priv = "private" in mods
            short_name = m_thm.group("name")
            ns = current_ns()
            qual_name = ".".join(ns) + "." + short_name if ns else short_name
            if not is_priv:
                record_public_decl(short_name, ns)

            decl_indent = len(line.expandtabs(4)) - len(line.expandtabs(4).lstrip(" "))
            end_idx = idx + 1
            while end_idx < n_lines:
                if _is_declaration_boundary(lines[end_idx], decl_indent):
                    break
                end_idx += 1

            chunk_ns = "\n".join(lines_ns[idx:end_idx])
            sig, proof, arms = split_theorem_signature_and_proof(chunk_ns)
            theorems.append(
                TheoremDecl(
                    name=short_name,
                    qualified_name=qual_name,
                    namespace=ns,
                    opened=current_opened(),
                    is_private=is_priv,
                    line=line_no,
                    full_text=chunk_ns,
                    signature=sig,
                    proof_body=proof,
                    match_arms=arms,
                )
            )
            idx = end_idx
            continue

        m_any = ANY_DECL_RE.match(line)
        if m_any:
            mods = m_any.group("mods").split()
            if "private" not in mods:
                record_public_decl(m_any.group("name"), current_ns())

        idx += 1

    return ParsedLeanFile(
        path=path,
        imports=imports,
        theorems=theorems,
        printed_axioms=printed_axioms,
        declared_public=declared_public,
        all_public_qualified=all_public_qualified,
        code_no_comments=no_comments,
        code_no_comments_no_strings=no_comments_no_strings,
    )


def is_gomodel_import(mod: str) -> bool:
    return mod == "Spec.GoModel" or mod.startswith("Spec.GoModel.")


def is_gomodel_unit_import(mod: str) -> bool:
    if mod == "Spec.GoModel":
        return True
    return mod.startswith("Spec.GoModel.") and mod != "Spec.GoModel.Runtime"


def is_independent_spec_import(mod: str) -> bool:
    if not mod.startswith("Spec."):
        return False
    if is_gomodel_import(mod):
        return False
    if mod == "Spec.Refinement" or mod.startswith("Spec.Refinement."):
        return False
    tail = mod[len("Spec.") :]
    if tail in ("VerifyGoModels", "Main") or tail.startswith("Export"):
        return False
    return True


def is_rule1_independent_spec_file(lean_file: Path, spec_dir: Path) -> bool:
    rel_parts = lean_file.relative_to(spec_dir).parts
    if not rel_parts:
        return False
    if rel_parts[0] in ("GoModel", "Refinement"):
        return False
    if len(rel_parts) == 1 and (
        rel_parts[0] in RULE1_EXCLUDED_FILES or rel_parts[0].startswith("Export")
    ):
        return False
    return True


def module_to_path(lean_root: Path, mod: str) -> Path:
    return lean_root.joinpath(*mod.split(".")).with_suffix(".lean")


def parse_go2lean_units(yml_path: Path) -> List[str]:
    """Stdlib-only parser extracting Spec.GoModel.<Unit> entries from verify/go2lean.yml."""
    text = yml_path.read_text(encoding="utf-8")
    lean_ns = "Spec.GoModel"
    units: List[str] = []
    in_units = False
    cur_name: Optional[str] = None
    cur_module: Optional[str] = None

    def flush_unit() -> None:
        nonlocal cur_name, cur_module
        if cur_module:
            units.append(cur_module)
        elif cur_name:
            units.append(f"{lean_ns}.{cur_name}" if "." not in cur_name else cur_name)
        cur_name = None
        cur_module = None

    for raw_line in text.splitlines():
        line = re.sub(r"#.*$", "", raw_line).rstrip()
        if not line.strip():
            continue

        if not line[0].isspace():
            if in_units:
                flush_unit()
                in_units = False
            m_ns = re.match(r"^lean_namespace\s*:\s*(\S+)\s*$", line)
            if m_ns:
                lean_ns = m_ns.group(1).strip("'\"")
            elif re.match(r"^units\s*:\s*$", line):
                in_units = True
            continue

        if in_units:
            m_item = re.match(r"^\s*-\s+name\s*:\s*(\S+)\s*$", line)
            if m_item:
                flush_unit()
                cur_name = m_item.group(1).strip("'\"")
                continue
            m_item_mod = re.match(r"^\s*-\s+lean_module\s*:\s*(\S+)\s*$", line)
            if m_item_mod:
                flush_unit()
                cur_module = m_item_mod.group(1).strip("'\"")
                continue
            m_mod = re.match(r"^\s+lean_module\s*:\s*(\S+)\s*$", line)
            if m_mod:
                cur_module = m_mod.group(1).strip("'\"")
                continue
            m_name = re.match(r"^\s+name\s*:\s*(\S+)\s*$", line)
            if m_name and cur_name is None:
                cur_name = m_name.group(1).strip("'\"")
                continue

    if in_units:
        flush_unit()

    return units


class ModuleSymbolIndex:
    """Lazy cache of declared public symbols per Lean module under spec/lean4/."""

    def __init__(self, lean_root: Path) -> None:
        self.lean_root = lean_root
        self._cache: Dict[str, Optional[ParsedLeanFile]] = {}
        self._path_cache: Dict[Path, ParsedLeanFile] = {}

    def parse_path(self, p: Path) -> ParsedLeanFile:
        resolved = p.resolve()
        if resolved not in self._path_cache:
            self._path_cache[resolved] = parse_lean_file(resolved)
        return self._path_cache[resolved]

    def get(self, mod: str) -> Optional[ParsedLeanFile]:
        if mod not in self._cache:
            p = module_to_path(self.lean_root, mod)
            self._cache[mod] = self.parse_path(p) if p.is_file() else None
        return self._cache[mod]

    def expand_modules(self, mods: Sequence[str], predicate: Callable[[str], bool]) -> Set[str]:
        """Transitively expand imported modules satisfying predicate."""
        seen: Set[str] = set()
        queue = list(mods)
        while queue:
            m = queue.pop()
            if m in seen:
                continue
            seen.add(m)
            parsed = self.get(m)
            if parsed is not None:
                for _, sub in parsed.imports:
                    if predicate(sub) and sub not in seen:
                        queue.append(sub)
        return seen

    def find_transitive_gomodel_import(self, start_mod: str) -> Optional[List[str]]:
        """BFS over local imports to find any transitive import of Spec.GoModel*."""
        visited: Set[str] = {start_mod}
        queue: deque[Tuple[str, List[str]]] = deque([(start_mod, [start_mod])])
        while queue:
            mod, chain = queue.popleft()
            if is_gomodel_import(mod):
                return chain
            parsed = self.get(mod)
            if parsed is None:
                continue
            for _, dep in parsed.imports:
                if is_gomodel_import(dep):
                    return chain + [dep]
                if dep not in visited:
                    visited.add(dep)
                    queue.append((dep, chain + [dep]))
        return None

    def build_matcher_data(
        self, mods: Set[str]
    ) -> Tuple[Set[str], Set[str], Dict[str, Set[str]]]:
        """Return (qualified_prefixes, exact_qualified_syms, ns_to_short_syms)."""
        prefixes: Set[str] = set()
        exact_syms: Set[str] = set()
        ns_syms: Dict[str, Set[str]] = {}

        for mod in mods:
            prefixes.add(mod + ".")
            parsed = self.get(mod)
            if parsed is None:
                continue
            exact_syms.update(parsed.all_public_qualified)
            for ns_str, shorts in parsed.declared_public.items():
                ns_syms.setdefault(ns_str, set()).update(shorts)
                if ns_str and ns_str != "Spec":
                    prefixes.add(ns_str + ".")

        return prefixes, exact_syms, ns_syms


def theorem_references_module_set(
    thm: TheoremDecl,
    prefixes: Set[str],
    exact_syms: Set[str],
    ns_syms: Dict[str, Set[str]],
) -> bool:
    """Check whether a theorem's signature (excluding its own name) references a symbol."""
    m = THEOREM_DECL_RE.match(thm.signature)
    sig_text = thm.signature[m.end() :] if m else thm.signature

    rel_prefixes: Set[str] = set()
    ns_parts = thm.namespace
    for k in range(1, len(ns_parts) + 1):
        enclosing = ".".join(ns_parts[:k]) + "."
        for p in prefixes:
            if p.startswith(enclosing) and len(p) > len(enclosing):
                rel_prefixes.add(p[len(enclosing) :])

    opened_shorts: Set[str] = set()
    for op in thm.opened:
        if op in ns_syms:
            opened_shorts.update(ns_syms[op])
        for k in range(1, len(ns_parts) + 1):
            cand = ".".join(ns_parts[:k]) + "." + op
            if cand in ns_syms:
                opened_shorts.update(ns_syms[cand])

    for tok_match in IDENT_PATH_RE.finditer(sig_text):
        tok = tok_match.group(0)
        if (
            tok.startswith("Spec.Refinement.")
            or tok == "Spec.GoModel.Runtime"
            or tok.startswith("Spec.GoModel.Runtime.")
        ):
            continue
        if tok in exact_syms:
            return True
        for p in prefixes:
            if tok.startswith(p) and len(tok) > len(p):
                return True
        for rp in rel_prefixes:
            if tok.startswith(rp) and len(tok) > len(rp):
                return True
        if "." not in tok and tok in opened_shorts:
            return True
        if "." in tok:
            for op in thm.opened:
                cand = f"{op}.{tok}"
                if cand in exact_syms:
                    return True
                for p in prefixes:
                    if cand.startswith(p) and len(cand) > len(p):
                        return True
    return False


def rel_str(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def check_lakefile_refinement_lib(lakefile_path: Path, root: Path) -> List[Violation]:
    violations: List[Violation] = []
    if not lakefile_path.is_file():
        violations.append(
            Violation(
                rule="Rule4",
                file=rel_str(lakefile_path, root),
                line=1,
                message="lakefile.lean not found while --require-refinement-lib is enabled",
            )
        )
        return violations

    cleaned = strip_lean_comments(lakefile_path.read_text(encoding="utf-8"), strip_strings=False)
    has_lib = bool(
        re.search(
            r"\blean_lib\s+(?:«(?:Spec\.)?Refinement»|(?:Spec\.)?Refinement)\b",
            cleaned,
        )
        or re.search(r"`Spec\.Refinement\b", cleaned)
    )
    if not has_lib:
        violations.append(
            Violation(
                rule="Rule4",
                file=rel_str(lakefile_path, root),
                line=1,
                message="lakefile.lean does not declare a Refinement library target (`lean_lib Refinement` / `Spec.Refinement`)",
            )
        )
    return violations


def run_checks(
    root: Path,
    refinement_only: Optional[Path] = None,
    skip_coverage: bool = False,
    require_refinement_lib: bool = False,
    specs_only: bool = False,
) -> Dict[str, object]:
    if specs_only and refinement_only is not None:
        raise ValueError("--specs-only cannot be combined with --refinement-only")

    lean_root = root / "spec" / "lean4"
    spec_dir = lean_root / "Spec"
    ref_dir = spec_dir / "Refinement"
    go2lean_yml = root / "verify" / "go2lean.yml"
    lakefile = lean_root / "lakefile.lean"

    violations: List[Violation] = []
    index = ModuleSymbolIndex(lean_root)

    # ------------------------------------------------------------------
    # Rule 1: Independent Spec Hygiene (recursive + transitive)
    # ------------------------------------------------------------------
    rule1_files_checked = 0
    if spec_dir.is_dir():
        for lean_file in sorted(spec_dir.rglob("*.lean")):
            if not is_rule1_independent_spec_file(lean_file, spec_dir):
                continue
            rule1_files_checked += 1
            parsed = index.parse_path(lean_file)
            rfile = rel_str(lean_file, root)
            for line_no, mod in parsed.imports:
                if is_gomodel_import(mod):
                    violations.append(
                        Violation(
                            rule="Rule1",
                            file=rfile,
                            line=line_no,
                            message=f"Independent spec must not import `{mod}`",
                        )
                    )
                else:
                    chain = index.find_transitive_gomodel_import(mod)
                    if chain is not None:
                        violations.append(
                            Violation(
                                rule="Rule1",
                                file=rfile,
                                line=line_no,
                                message=(
                                    f"Independent spec transitively imports `{chain[-1]}` "
                                    f"via {' -> '.join(chain)}"
                                ),
                            )
                        )

    # Determine Refinement files to inspect.
    if specs_only:
        refinement_files: List[Path] = []
    elif refinement_only is not None:
        target = refinement_only if refinement_only.is_absolute() else (root / refinement_only)
        if not target.is_file():
            raise FileNotFoundError(f"Refinement file not found: {target}")
        refinement_files = [target]
    elif ref_dir.is_dir():
        refinement_files = sorted(ref_dir.rglob("*.lean"))
    else:
        refinement_files = []

    # ------------------------------------------------------------------
    # Rule 2 & Rule 3a: Refinement Bidirectional Coupling + Anti-Trivial Ban
    # ------------------------------------------------------------------
    refinement_theorems_checked = 0
    imported_indep_files_for_ref_only: Set[Path] = set()

    for rf in refinement_files:
        parsed = index.parse_path(rf)
        rfile = rel_str(rf, root)

        gm_direct = [mod for _, mod in parsed.imports if is_gomodel_unit_import(mod)]
        sp_direct = [mod for _, mod in parsed.imports if is_independent_spec_import(mod)]

        for sp_mod in sp_direct:
            sp_path = module_to_path(lean_root, sp_mod)
            if sp_path.is_file():
                imported_indep_files_for_ref_only.add(sp_path)

        if not gm_direct:
            violations.append(
                Violation(
                    rule="Rule2",
                    file=rfile,
                    line=1,
                    message="Refinement file must import at least one Spec.GoModel.* unit module (excluding Runtime)",
                )
            )
        if not sp_direct:
            violations.append(
                Violation(
                    rule="Rule2",
                    file=rfile,
                    line=1,
                    message="Refinement file must import at least one independent Spec.* module",
                )
            )

        gm_expanded = index.expand_modules(gm_direct, is_gomodel_unit_import)
        sp_expanded = index.expand_modules(sp_direct, is_independent_spec_import)
        gm_prefixes, gm_exact, gm_ns = index.build_matcher_data(gm_expanded)
        sp_prefixes, sp_exact, sp_ns = index.build_matcher_data(sp_expanded)

        public_thms = [t for t in parsed.theorems if not t.is_private]
        if not public_thms:
            violations.append(
                Violation(
                    rule="Rule2",
                    file=rfile,
                    line=1,
                    message="Refinement file declares no non-private theorems/lemmas",
                )
            )

        for thm in public_thms:
            refinement_theorems_checked += 1

            # Rule 2: signature-only bidirectional symbol coupling.
            has_gm = theorem_references_module_set(thm, gm_prefixes, gm_exact, gm_ns)
            has_sp = theorem_references_module_set(thm, sp_prefixes, sp_exact, sp_ns)
            if not has_gm:
                violations.append(
                    Violation(
                        rule="Rule2",
                        file=rfile,
                        line=thm.line,
                        message=(
                            f"Theorem `{thm.qualified_name}` signature does not reference any symbol "
                            f"from imported Spec.GoModel.* unit modules"
                        ),
                    )
                )
            if not has_sp:
                violations.append(
                    Violation(
                        rule="Rule2",
                        file=rfile,
                        line=thm.line,
                        message=(
                            f"Theorem `{thm.qualified_name}` signature does not reference any symbol "
                            f"from imported independent Spec.* modules"
                        ),
                    )
                )

            # Rule 3a: anti-trivial proof ban.
            trivial_reason = is_trivial_refinement_proof(thm.proof_body, thm.match_arms)
            if trivial_reason is not None:
                violations.append(
                    Violation(
                        rule="Rule3",
                        file=rfile,
                        line=thm.line,
                        message=f"Theorem `{thm.qualified_name}` rejected: {trivial_reason}",
                    )
                )

    # ------------------------------------------------------------------
    # Rule 3b: Soundness Token Ban, `import Lean` Ban & #print axioms Completeness
    # ------------------------------------------------------------------
    if specs_only:
        if spec_dir.is_dir():
            soundness_files = [
                f
                for f in sorted(spec_dir.rglob("*.lean"))
                if f.relative_to(spec_dir).parts[0] != "Refinement"
            ]
        else:
            soundness_files = []
    elif refinement_only is not None:
        soundness_files = sorted(set(refinement_files) | imported_indep_files_for_ref_only)
    elif spec_dir.is_dir():
        soundness_files = sorted(spec_dir.rglob("*.lean"))
    else:
        soundness_files = []

    soundness_theorems_checked = 0
    for sf in soundness_files:
        parsed = index.parse_path(sf)
        sfile = rel_str(sf, root)

        for line_no, mod in parsed.imports:
            if mod == "Lean" or mod.startswith("Lean."):
                violations.append(
                    Violation(
                        rule="Rule3",
                        file=sfile,
                        line=line_no,
                        message=f"Forbidden metaprogramming import `import {mod}` found",
                    )
                )

        for line_no, line in enumerate(parsed.code_no_comments_no_strings.splitlines(), start=1):
            for m in FORBIDDEN_TOKEN_RE.finditer(line):
                violations.append(
                    Violation(
                        rule="Rule3",
                        file=sfile,
                        line=line_no,
                        message=f"Forbidden soundness token `{m.group(1)}` found",
                    )
                )

        for thm in parsed.theorems:
            if thm.is_private:
                continue
            soundness_theorems_checked += 1
            if thm.qualified_name not in parsed.printed_axioms:
                violations.append(
                    Violation(
                        rule="Rule3",
                        file=sfile,
                        line=thm.line,
                        message=f"Missing `#print axioms {thm.qualified_name}` for non-private theorem",
                    )
                )

    # ------------------------------------------------------------------
    # Rule 4: go2lean.yml Unit Coverage (Signature-Verified) & Lakefile Hygiene
    # ------------------------------------------------------------------
    covered_units: List[str] = []
    uncovered_units: List[str] = []
    total_units = 0
    check_coverage = not skip_coverage and not specs_only

    if check_coverage:
        if not go2lean_yml.is_file():
            violations.append(
                Violation(
                    rule="Rule4",
                    file=rel_str(go2lean_yml, root),
                    line=1,
                    message="verify/go2lean.yml not found",
                )
            )
        else:
            all_units = parse_go2lean_units(go2lean_yml)
            total_units = len(all_units)
            all_ref_files = sorted(ref_dir.rglob("*.lean")) if ref_dir.is_dir() else []
            ref_entries: List[Tuple[ParsedLeanFile, Set[str]]] = []
            for rf in all_ref_files:
                parsed_rf = index.parse_path(rf)
                gm_direct = [mod for _, mod in parsed_rf.imports if is_gomodel_unit_import(mod)]
                gm_exp = index.expand_modules(gm_direct, is_gomodel_unit_import)
                ref_entries.append((parsed_rf, gm_exp))

            for unit in all_units:
                u_prefixes, u_exact, u_ns = index.build_matcher_data({unit})
                is_covered = False
                for parsed_rf, gm_exp in ref_entries:
                    if unit not in gm_exp:
                        continue
                    for thm in parsed_rf.theorems:
                        if thm.is_private:
                            continue
                        if theorem_references_module_set(thm, u_prefixes, u_exact, u_ns):
                            is_covered = True
                            break
                    if is_covered:
                        break
                if is_covered:
                    covered_units.append(unit)
                else:
                    uncovered_units.append(unit)
                    violations.append(
                        Violation(
                            rule="Rule4",
                            file=rel_str(go2lean_yml, root),
                            line=1,
                            message=(
                                f"Extracted unit `{unit}` is not referenced in the signature of "
                                f"any non-private theorem in spec/lean4/Spec/Refinement/*.lean"
                            ),
                        )
                    )

    if require_refinement_lib:
        violations.extend(check_lakefile_refinement_lib(lakefile, root))

    return {
        "ok": len(violations) == 0,
        "summary": {
            "specs_only": specs_only,
            "rule1_independent_specs_checked": rule1_files_checked,
            "rule2_refinement_files_checked": len(refinement_files),
            "rule2_refinement_theorems_checked": refinement_theorems_checked,
            "rule3_soundness_files_checked": len(soundness_files),
            "rule3_public_theorems_checked": soundness_theorems_checked,
            "rule4_coverage_checked": check_coverage,
            "rule4_units_total": total_units,
            "rule4_units_covered": len(covered_units),
            "rule4_units_uncovered": uncovered_units,
            "rule4_lakefile_checked": require_refinement_lib,
            "violation_count": len(violations),
        },
        "violations": [v.to_dict() for v in violations],
    }


def format_text_report(result: Dict[str, object]) -> str:
    summary = result["summary"]
    violations = result["violations"]
    lines = [
        f"Lean Non-Vacuity Gate: {'PASS' if result['ok'] else 'FAIL'}",
        f"  Rule 1 (Independent Spec Hygiene): checked {summary['rule1_independent_specs_checked']} spec file(s)",
        f"  Rule 2 (Refinement Coupling): checked {summary['rule2_refinement_files_checked']} file(s), "
        f"{summary['rule2_refinement_theorems_checked']} public theorem(s)",
        f"  Rule 3 (Anti-Trivial & Soundness): checked {summary['rule3_soundness_files_checked']} file(s), "
        f"{summary['rule3_public_theorems_checked']} public theorem(s)",
    ]
    if summary["rule4_coverage_checked"]:
        lines.append(
            f"  Rule 4 (Unit Coverage): {summary['rule4_units_covered']}/{summary['rule4_units_total']} "
            f"go2lean.yml unit(s) covered"
        )
    elif summary.get("specs_only"):
        lines.append("  Rule 4 (Unit Coverage): skipped (--specs-only)")
    else:
        lines.append("  Rule 4 (Unit Coverage): skipped (--skip-coverage)")
    if summary["rule4_lakefile_checked"]:
        lines.append("  Rule 4 (Lakefile Hygiene): checked (--require-refinement-lib)")
    lines.append(f"  Violations: {summary['violation_count']}")
    for v in violations:
        lines.append(f"  [{v['rule']}] {v['file']}:{v['line']}: {v['message']}")
    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Check the 4-Rule Lean 4 Non-Vacuity Contract."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (default: parent of scripts/)",
    )
    parser.add_argument(
        "--refinement-only",
        type=Path,
        default=None,
        help="Check a single refinement .lean file (and its imported local Spec/*.lean files)",
    )
    parser.add_argument(
        "--specs-only",
        action="store_true",
        help="Run Rules 1 and 3b across all non-Refinement Spec/**/*.lean files",
    )
    parser.add_argument(
        "--skip-coverage",
        action="store_true",
        help="Skip Rule 4 verify/go2lean.yml unit coverage check",
    )
    parser.add_argument(
        "--require-refinement-lib",
        action="store_true",
        help="Require spec/lean4/lakefile.lean to declare a Refinement library target",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit JSON output instead of human-readable text",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    try:
        result = run_checks(
            root=args.root.resolve(),
            refinement_only=args.refinement_only,
            skip_coverage=args.skip_coverage,
            require_refinement_lib=args.require_refinement_lib,
            specs_only=args.specs_only,
        )
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(format_text_report(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
