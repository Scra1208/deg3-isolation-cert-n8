#!/usr/bin/env python3
"""
Standalone exact arithmetic and Lean 4 kernel/axiom verifier for:
  - Deg3Isolation.lean (All-N Sensitivity-6 Isolation & Block-Collapse Reduction)
  - Deg3CertN8.lean (Exact n = 8 Certificate Complexity Bound C(f) <= 6)
  - Deg3CertN9.lean (Exact n = 9 Certificate Complexity Bound C(f) <= 6 & s<=5 Witness)
  - Deg3CertN10.lean (n = 10 Partial Bounds: C<=7, S5U5 C<=6, & s<=5 Witness)

Zero external Python dependencies; uses only the Python 3 standard library and `lake`.
"""
from __future__ import annotations

import math
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"native_decide",
    r"Lean\.ofReduceBool",
    r"implemented_by",
    r"\bextern\b",
]
LEAN_MODULES = (
    "Deg3Isolation.lean",
    "Deg3CertN8.lean",
    "Deg3CertN9.lean",
    "Deg3CertN10.lean",
    "Deg3CertN10S4U6.lean",
)


def find_lake() -> str:
    lake = shutil.which("lake")
    if lake:
        return lake
    fallback = Path.home() / ".elan" / "bin" / "lake"
    if fallback.exists():
        return str(fallback)
    raise FileNotFoundError("Could not find `lake` on PATH or at ~/.elan/bin/lake")


def check_level_identity(name: str, n: int, d: int, coeffs: list[tuple[int, int]]) -> None:
    """Verify sum_{(a, k)} a * sum_{|x|=k} m(x) == 0 for EVERY monomial mask m of weight <= d."""
    for w in range(d + 1):
        val = sum(a * (0 if k < w else math.comb(n - w, k - w)) for a, k in coeffs)
        assert val == 0, f"{name} failed binomial check at weight {w}: got {val}"

    for w in range(d + 1):
        mask = (1 << w) - 1
        level_sums = [0] * (n + 1)
        for x in range(1 << n):
            if (x & mask) == mask:
                level_sums[x.bit_count()] += 1
        val = sum(a * level_sums[k] for a, k in coeffs)
        assert val == 0, f"{name} failed brute-force cube check at weight {w}: got {val}"


def check_witness_poly7() -> None:
    """Verify the explicit 31-monomial deg-3 witness fWitness7 has deg=3, s<=5, C>=6, D>=6."""
    monos = [
        (1, [0]), (1, [1]), (-1, [0, 1]), (1, [2]), (-1, [0, 2]), (-1, [1, 2]),
        (1, [3]), (-1, [0, 3]), (-1, [1, 3]), (-1, [2, 3]), (1, [0, 2, 3]), (1, [1, 2, 3]),
        (1, [4]), (-1, [0, 4]), (-1, [1, 4]), (1, [0, 1, 4]), (-1, [2, 4]), (1, [0, 2, 4]),
        (-1, [3, 4]), (1, [1, 3, 4]), (-1, [2, 5]), (1, [1, 2, 5]), (1, [2, 4, 5]),
        (-1, [0, 6]), (1, [0, 1, 6]), (-1, [3, 6]), (1, [0, 3, 6]), (1, [3, 4, 6]),
        (1, [5, 6]), (-1, [1, 5, 6]), (-1, [4, 5, 6]),
    ]
    assert len(monos) == 31
    assert max(len(vs) for _, vs in monos) == 3

    def eval_f(x: int) -> int:
        val = 0
        for c, vs in monos:
            if all((x >> v) & 1 for v in vs):
                val += c
        assert val in (0, 1), f"Non-Boolean value {val} at {x:#x}"
        return val

    vals = [eval_f(x) for x in range(1 << 7)]
    max_s = 0
    for x in range(1 << 7):
        s = sum(1 for i in range(7) if vals[x ^ (1 << i)] != vals[x])
        if s > max_s:
            max_s = s
    assert max_s == 5, f"Expected max sensitivity 5, got {max_s}"
    assert vals[0] == 0
    for i in range(5):
        assert vals[1 << i] == 1
    assert vals[(1 << 5) | (1 << 6)] == 1


def check_exact_forcing() -> None:
    # 1. B_3 <= 6 on n=7: 10*S0 - 4*S1 + S2 - S6 + 4*S7 = 0
    check_level_identity("deg3_level_id_7", 7, 3, [(10, 0), (-4, 1), (1, 2), (-1, 6), (4, 7)])
    assert 21 + 4 * 1 - 0 == 25 < 28

    # 2. Theorem 1 (n=6 slices):
    check_level_identity("deg3_level_id_6a", 6, 3, [(15, 0), (-8, 1), (3, 2), (-1, 4), (3, 6)])
    check_level_identity("deg3_level_id_6b", 6, 3, [(9, 0), (-5, 1), (2, 2), (-1, 4), (1, 5)])
    assert 3 * 15 + 3 * 1 - 0 == 48
    assert -5 * 6 + 2 * 15 == 0

    # 3. Theorem 1 quadratic identities on h = g(u,1) - g(u,0):
    check_level_identity("deg2_level_id_6a", 6, 2, [(5, 0), (-1, 2), (1, 4), (-5, 6)])
    check_level_identity("deg2_level_id_6b", 6, 2, [(-45, 0), (20, 1), (-6, 2), (1, 4)])

    # 4. Theorem 2 4-variable cubic alternating sum: S0 - S1 + S2 - S3 + S4 = 0
    check_level_identity("deg3_alt_sum_4", 4, 3, [(1, 0), (-1, 1), (1, 2), (-1, 3), (1, 4)])
    assert 6 - 4 + 0 == 2 > 0
    for b1 in (0, 1):
        assert 4 - 2 * b1 != 0

    # 5. n=9/n=10 witness polynomial check
    check_witness_poly7()


def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def audit_lean_module(lake: str, path: Path) -> tuple[int, float, list[str]]:
    src = path.read_text(encoding="utf-8")
    code_only = strip_lean_comments(src)
    for pat in FORBIDDEN_PATTERNS:
        m = re.search(pat, code_only)
        assert m is None, f"Forbidden construct `{m.group(0)}` found in {path.name}"

    # Match top-level theorem declarations (excluding `private theorem`), tracking active namespaces.
    ns_stack: list[str] = []
    theorems: list[str] = []
    for line in code_only.splitlines():
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_'.]+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_'.]+)\s*$", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^theorem\s+([A-Za-z0-9_'.]+)", line)
        if m_thm:
            name = m_thm.group(1)
            fq = ".".join(ns_stack + [name]) if ns_stack else name
            theorems.append(fq)
    assert theorems, f"No theorems found in {path.name}"

    audit_block = "\n".join(f"#print axioms {thm}" for thm in theorems)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False, encoding="utf-8") as tmp:
        tmp.write(src + "\n\n" + audit_block + "\n")
        tmp_path = Path(tmp.name)

    try:
        t0 = time.monotonic()
        proc = subprocess.run(
            [lake, "env", "lean", tmp_path.name],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=600,
        )
        elapsed = round(time.monotonic() - t0, 2)
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 0, f"Lean kernel failed on {path.name}:\n{combined}"
        assert "declaration uses 'sorry'" not in combined, f"Lean reported sorry in {path.name}"

        found_axioms: set[str] = set()
        audited: set[str] = set()
        for line in combined.splitlines():
            m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line.strip())
            if m_dep:
                thm_name, ax_str = m_dep.group(1), m_dep.group(2)
                short = thm_name.split(".")[-1]
                audited.add(thm_name)
                audited.add(short)
                axs = [a.strip() for a in ax_str.split(",") if a.strip()]
                for a in axs:
                    assert a in ALLOWED_AXIOMS, f"Disallowed axiom `{a}` in {thm_name} ({path.name})"
                    found_axioms.add(a)
                continue
            m_none = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
            if m_none:
                thm_name = m_none.group(1)
                audited.add(thm_name)
                audited.add(thm_name.split(".")[-1])

        missing = [t for t in theorems if t not in audited]
        assert not missing, f"Missing axiom audit output for theorems in {path.name}: {missing[:5]}"
        return len(theorems), elapsed, sorted(found_axioms)
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> None:
    check_exact_forcing()
    print("IDENTITIES_OK: all 6 exact integer level-sum identities, forcing bounds, and fWitness7 verified.")

    lake = find_lake()
    build = subprocess.run([lake, "build"], cwd=ROOT, capture_output=True, text=True, timeout=600)
    assert build.returncode == 0, f"`lake build` failed:\n{build.stdout}\n{build.stderr}"
    assert "sorry" not in (build.stdout + build.stderr), "`lake build` emitted sorry warning"
    print("LAKE_BUILD_OK: Deg3Isolation, Deg3CertN8, Deg3CertN9, Deg3CertN10, and Deg3CertN10S4U6 built cleanly.")

    for fname in LEAN_MODULES:
        count, elapsed, axs = audit_lean_module(lake, ROOT / fname)
        print(f"LEAN_OK {fname}: theorems={count} elapsed={elapsed}s axioms={axs}")

    print("VERIFIED_EXACT: PASS")


if __name__ == "__main__":
    main()
