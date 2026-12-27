#!/usr/bin/env python3
"""
Mechanical 1-to-1 correspondence verifier between:
  1. Actual SageMath certificate JSON output (--actual)
  2. Committed deterministic expected summary (--expected)
  3. Lean 4 VerifyAxioms.lean output (--axioms)
  4. Lean 4 theorem source (--lean)
  5. SageMath certificate scripts (--cert-dir)

Exits with status 0 iff every single check passes with zero discrepancies.
"""

import argparse
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom ", re.compile(r"\baxiom\s+")),
    ("unsafe", re.compile(r"\bunsafe\b")),
]
OR_TRUE_RE = re.compile(r"\bor\s+True\b")


def parse_lean_public_theorems(lean_path: Path) -> set[str]:
    text = lean_path.read_text(encoding="utf-8")
    ns_match = re.search(r"^namespace\s+([A-Za-z0-9_.]+)", text, flags=re.M)
    if not ns_match:
        raise ValueError(f"Could not find namespace declaration in {lean_path}")
    ns = ns_match.group(1)
    names = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", text, flags=re.M)
    return {f"{ns}.{n}" for n in names}


def parse_axioms_output(axioms_path: Path) -> dict[str, set[str]]:
    text = axioms_path.read_text(encoding="utf-8")
    # Check for unexpected Lean error/warning lines first
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("error:") or s.startswith("warning:"):
            raise ValueError(f"Unexpected diagnostic in axioms output: {s}")
    parsed: dict[str, set[str]] = {}
    # Lean 4 wraps long `#print axioms` lists across multiple lines, e.g.:
    #   'RationalDiophantine.C4FiveEdge.foo' depends on axioms: [propext,
    #    Classical.choice,
    #    Quot.sound]
    re_deps = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", flags=re.S)
    re_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    for m in re_deps.finditer(text):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        parsed[thm] = axs
    for m0 in re_none.finditer(text):
        thm = m0.group(1).strip()
        parsed[thm] = set()
    return parsed


def check_forbidden_lean_tokens(lean_dir: Path) -> list[str]:
    errors = []
    for lf in sorted(lean_dir.glob("*.lean")):
        if lf.name == "VerifyAxioms.lean":
            continue
        text = lf.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), start=1):
            for label, pat in FORBIDDEN_LEAN_PATTERNS:
                if pat.search(line):
                    errors.append(f"{lf.name}:{lineno}: forbidden Lean token '{label}' found: {line.strip()}")
    return errors


def check_sage_or_true(cert_dir: Path) -> list[str]:
    errors = []
    for sf in sorted(cert_dir.glob("*.sage")):
        text = sf.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), start=1):
            code_part = line.split("#", 1)[0]
            if OR_TRUE_RE.search(code_part):
                errors.append(f"{sf.name}:{lineno}: forbidden 'or True' in executable code: {line.strip()}")
    return errors


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify 1-to-1 SageMath <-> Lean 4 correspondence.")
    ap.add_argument("--actual", required=True, type=Path, help="Actual JSON output from c4_five_edge_cert.sage")
    ap.add_argument("--expected", required=True, type=Path, help="Committed cert/expected_cert_summary.json")
    ap.add_argument("--axioms", required=True, type=Path, help="Output from `lake env lean VerifyAxioms.lean`")
    ap.add_argument("--lean", required=True, type=Path, help="Path to lean/C4_FiveEdge_Theorems.lean")
    ap.add_argument("--cert-dir", required=True, type=Path, help="Path to cert/ directory")
    args = ap.parse_args()

    errors: list[str] = []

    # 1. Exact deterministic JSON equality
    actual = json.loads(args.actual.read_text(encoding="utf-8"))
    expected = json.loads(args.expected.read_text(encoding="utf-8"))
    if actual != expected:
        errors.append("MISMATCH: actual Sage JSON output differs from expected_cert_summary.json!")

    if expected.get("status") != "PROVEN_ZERO_HOLE":
        errors.append(f"Unexpected status: {expected.get('status')}")
    orbits = expected.get("orbits", [])
    if len(orbits) != 15:
        errors.append(f"Expected 15 orbits, got {len(orbits)}")
    for orb in orbits:
        if orb.get("status") != "EXCLUDED":
            errors.append(f"Orbit {orb.get('id')} is not EXCLUDED: {orb.get('status')}")
        if not orb.get("lean_theorems"):
            errors.append(f"Orbit {orb.get('id')} has empty lean_theorems list")

    # 2. Lean theorem existence & axiom audit (both directions!)
    lean_public = parse_lean_public_theorems(args.lean)
    axioms_map = parse_axioms_output(args.axioms)

    # Collect all theorems referenced in expected_cert_summary.json
    referenced_thms: set[str] = set(expected.get("foundations_lean_theorems", []))
    for orb in orbits:
        referenced_thms.update(orb.get("lean_theorems", []))

    missing_in_lean = sorted(referenced_thms - lean_public)
    if missing_in_lean:
        errors.append(f"Referenced theorems missing from {args.lean.name}: {missing_in_lean}")

    missing_in_axioms_ref = sorted(referenced_thms - set(axioms_map.keys()))
    if missing_in_axioms_ref:
        errors.append(f"Referenced theorems missing from VerifyAxioms output: {missing_in_axioms_ref}")

    missing_in_axioms_all = sorted(lean_public - set(axioms_map.keys()))
    if missing_in_axioms_all:
        errors.append(f"Public theorems in {args.lean.name} not audited in VerifyAxioms: {missing_in_axioms_all}")

    for thm, axs in sorted(axioms_map.items()):
        extra = axs - ALLOWED_AXIOMS
        if extra:
            errors.append(f"Non-standard axiom(s) {sorted(extra)} in theorem {thm}")

    # 3. Forbidden token checks in Lean & Sage
    errors.extend(check_forbidden_lean_tokens(args.lean.parent))
    errors.extend(check_sage_or_true(args.cert_dir))

    if errors:
        print("CORRESPONDENCE CHECK FAILED:")
        for e in errors:
            print(f"  [ERROR] {e}")
        return 1

    print("============================================================================")
    print("  [PASS] 1-TO-1 SAGE <-> LEAN MECHANICAL CORRESPONDENCE VERIFIED!")
    print(f"  - Deterministic JSON match:         EXACT (15/15 orbits EXCLUDED)")
    print(f"  - Public Lean theorems in file:     {len(lean_public)}")
    print(f"  - Theorems audited by VerifyAxioms: {len(axioms_map)} (100% standard axioms only)")
    print(f"  - Theorems mapped to Sage summary:  {len(referenced_thms)}/{len(lean_public)}")
    print(f"  - Forbidden Lean tokens:            0")
    print(f"  - Executable 'or True' in cert/:    0")
    print("============================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())
