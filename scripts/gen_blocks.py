"""Generate exact block matrices (mirroring FourNum.NV definitions) and LU certificates.

Usage: py -I gen_blocks.py <CertA2.lean path> <output .lean path>
"""
import sys, re
from fractions import Fraction as Fr
from math import comb

def gbinom(x, k):
    if x >= 0:
        return comb(x, k)
    return (-1) ** k * comb(-x + k - 1, k)

def harm(n):
    return sum((Fr(1, i + 1) for i in range(n)), Fr(0))

def tsum(c2, c3, l):
    s = Fr(0)
    for n in range(1, l + 1):
        s += (c2 / Fr(n * n) + c3 * harm(n - 1) / n) / Fr(2 ** n)
    return s

def qc(l, k, r):
    s = Fr(0)
    for u in range(r, k):
        s += Fr(gbinom(-l, k - 1 - u), u + 1) * comb(l - 1, u - r)
    return s

def dcoef(r, j):
    return Fr((-1) ** (r - 1 - j), r - j)

def m0val(r):
    return Fr(1) if r == 0 else Fr(2)

def m1val(r):
    return Fr(0) if r == 0 else harm(r - 1) + harm(r)

def nclosed(c2, c3, l, k):
    # alpha = 2, c1 = 0, xi = 0, x = 1
    v = Fr(2 ** l) * gbinom(-l, k) * (0 - tsum(c2, c3, l))
    v += (c3 * harm(l)) * sum((qc(l, k, r) * m0val(r) for r in range(k)), Fr(0))
    v -= c3 * sum((qc(l, k, r) * m1val(r) for r in range(k)), Fr(0))
    v -= c2 * sum((qc(l, k, r) * sum((dcoef(r, j) * m0val(j) for j in range(r)), Fr(0))
                   for r in range(k)), Fr(0))
    return v

def g1(c2, c3, l1, k1):
    v = -Fr(2 ** l1) * gbinom(-(l1 + 1), k1) * tsum(c2, c3, l1)
    v += c3 * harm(l1) * sum((qc(l1 + 1, k1, r) for r in range(k1)), Fr(0))
    v -= c3 * sum((qc(l1 + 1, k1, r) * harm(r) for r in range(k1)), Fr(0))
    v -= c2 * sum((qc(l1 + 1, k1, r) * sum((dcoef(r, j) for j in range(r)), Fr(0))
                   for r in range(k1)), Fr(0))
    return v

def lagr(K0, g, m0):
    return [[sum((Fr((-1) ** l1 * comb(K0 - 1, l1)) * gbinom(-(l1 + 1), i) * g(l1, k)
                  for l1 in range(K0)), Fr(0)) for k in range(m0)] for i in range(m0)]

def msmall(m0, K0, c2, c3):
    return lagr(K0, lambda l1, k: nclosed(c2, c3, l1 + 1, k), m0)

def b1(m0, K0, c2, c3):
    return lagr(K0, lambda l1, k: g1(c2, c3, l1, k), m0)

def lu(M):
    n = len(M)
    A = [row[:] for row in M]
    L = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        if A[c][c] == 0:
            return None
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            L[r][c] = f
            for j in range(c, n):
                A[r][j] -= f * A[c][j]
    return L, A

def leval(P, t):
    return sum((Fr(c) * t ** i for i, c in enumerate(P)), Fr(0))

def fr(x):
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"

def mat(M):
    return "!![" + ";\n    ".join(", ".join(fr(x) for x in row) for row in M) + "]"

def main():
    cert = open(sys.argv[1], encoding="utf-8").read()
    def getlist(name):
        m = re.search(r"def " + name + r" : List Int := \[([^\]]*)\]", cert)
        return [int(x) for x in m.group(1).split(",")]
    def getval(name):
        m = re.search(r"def " + name + r" : (?:Int|Nat) := (-?\d+)", cert)
        return int(m.group(1))
    fams = [
        ("MS67", "Msmall", 6, 7, msmall, "P_6_7"),
        ("BB67", "B1", 6, 7, b1, "Q_6_7"),
        ("MS78", "Msmall", 7, 8, msmall, "P_7_8"),
        ("BB78", "B1", 7, 8, b1, "Q_7_8"),
    ]
    out = []
    for tag, fn, m0, K0, f, pname in fams:
        P = getlist(pname)
        cont = Fr(getval(pname + "_contNum"), getval(pname + "_contDen"))
        E2 = f(m0, K0, Fr(1), Fr(0))
        E3 = f(m0, K0, Fr(0), Fr(1))
        out.append(f"def {tag}_2 : Matrix (Fin {m0}) (Fin {m0}) ℚ := {mat(E2)}\n")
        out.append(f"def {tag}_3 : Matrix (Fin {m0}) (Fin {m0}) ℚ := {mat(E3)}\n")
        for t in range(m0 + 1):
            M = [[E2[i][j] + t * E3[i][j] for j in range(m0)] for i in range(m0)]
            res = lu(M)
            assert res is not None, (tag, t)
            L, U = res
            d = Fr(1)
            for i in range(m0):
                d *= U[i][i]
            ok = d == cont * leval(P, Fr(t))
            print(tag, t, "det matches cont*P(t):", ok, file=sys.stderr)
            out.append(f"def {tag}_L{t} : Matrix (Fin {m0}) (Fin {m0}) ℚ := {mat(L)}\n")
            out.append(f"def {tag}_U{t} : Matrix (Fin {m0}) (Fin {m0}) ℚ := {mat(U)}\n")
        cs = f"(({cont.numerator} : ℚ) / {cont.denominator})"
        thm = [f"set_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in",
               f"theorem {tag}_dets : ∀ t : Fin {m0 + 1}, ({tag}_2 + ((t : ℕ) : ℚ) • {tag}_3).det =",
               f"    {cs} * leval {pname} ((t : ℕ) : ℚ) := by",
               "  intro t", "  fin_cases t"]
        for t in range(m0 + 1):
            thm.append(f"  · exact det_eq_of_LU _ {tag}_L{t} {tag}_U{t} _ (by decide +kernel)")
        out.append("\n".join(thm) + "\n")
    head = "import Mathlib\nimport HexagonProofs.FourNum.NVCert\n\n/-! Generated data: block matrices at (c2,c3) = (1,0), (0,1) and LU certificates (scratch script gen_blocks.py). -/\n\nnamespace FourNum.NV\n\nopen FourNum.Certificates.NonVanishingA2\n\n"
    open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(head + "\n".join(out) + "\nend FourNum.NV\n")

main()
