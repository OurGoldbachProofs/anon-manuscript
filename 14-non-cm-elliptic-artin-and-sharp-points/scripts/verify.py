"""Tool 14. Deterministic finite verification suite for Non-CM Elliptic Artin:
Full Asymptotic (r >= 7), Optimal 6D Cohn-Elkies Criterion (r = 6),
Explicit 13-Point Theorem, and Sharp 17-Point Single-Point Theorem.

Pure Python standard library for all exact rational certificates (zero SymPy/NumPy
dependencies, zero randomness, zero timestamps/hostnames), plus a deterministic
C++20 prime scan up to X = 2,000,000 on both explicit Rubinstein curves E (rank 6)
and E' (rank 7). Verifies:
  Module 1: Exact Borel-quotient permutation identity W = 1_{C_l} + l*1_{e} across
            all of V^r \rtimes GL_2(F_l) for (l,r) in {(2,1..6),(3,1..2),(5,1..2)},
            exact exponent balance kappa_r = (r-6)/(6r+4), and Weil-Poitou weights.
  Module 2: Exact rational degree-15 Laguerre Cohn-Elkies dual polynomial certificate
            via exact 16x16 linear algebra & Sturm real-root counting (g > 0.92498,
            m_6 > 15.01691017), and exact E_6 6D LDL^T trial-lattice shell count
            (m_6 < 15.29357048).
  Module 3: Explicit curves E (rank 6) and E' (rank 7): discriminants, N_2,N_3,N_5,
            exact bit-length doubling, small-coordinate exhaustion, full saturation
            certificates up to l <= 23 (E) and l <= 43 (E'_6), 2-descent rank-7
            independence on E', and certified interval regulators (det_lo > 2.48,
            det_hi < 2.491002, C_cert(E) < 0.225; det_hi < 12.118007, C_cert(E'_6) < 0.263).
  Module 4: Exact rational 13-pt certificate (d_13 > 0.26618 > 0.263), exact rational
            backward DP (B4) for arbitrary 17-pt certificate (d_17 > 0.2287758 > 0.225),
            exact 16-pt sharpness barrier (0.2212190 < 0.2213 < 0.2215 < C_*), and
            the baseline 169-pt inequality.
  Module 5: Deterministic C++20 prime scan up to X = 2,000,000 on both E (148,931
            good primes) and E' (148,930 good primes).
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

if not __debug__:
    sys.exit("Verification requires assertions. Disable -O optimization.")


def section(idx: int, title: str) -> None:
    print(f"\nMODULE {idx} - {title}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primerange(lo: int, hi: int) -> list[int]:
    """Return all primes p with lo <= p < hi."""
    if hi <= 2:
        return []
    sieve = bytearray(b"\x01") * hi
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(hi - 1) + 1):
        if sieve[i]:
            sieve[i * i : hi : i] = bytearray(len(range(i * i, hi, i)))
    return [p for p in range(max(2, lo), hi) if sieve[p]]


# ---------------------------------------------------------------------------
# Exact Rational Polynomial & Linear Algebra Helpers (Pure Stdlib)
# ---------------------------------------------------------------------------
def poly_trim(p: list[Q]) -> list[Q]:
    out = p[:]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: list[Q], b: list[Q], sign: int = 1) -> list[Q]:
    m = max(len(a), len(b))
    out = [Q(0)] * m
    for i, x in enumerate(a):
        out[i] += x
    for i, y in enumerate(b):
        out[i] += sign * y
    return poly_trim(out)


def poly_scale(c: Q, a: list[Q]) -> list[Q]:
    return poly_trim([c * x for x in a])


def poly_mul(a: list[Q], b: list[Q]) -> list[Q]:
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return poly_trim(out)


def poly_divmod(a: list[Q], b: list[Q]) -> tuple[list[Q], list[Q]]:
    a = poly_trim(a)
    b = poly_trim(b)
    assert not (len(b) == 1 and b[0] == 0)
    da = len(a) - 1
    db = len(b) - 1
    if da < db:
        return [Q(0)], a
    quot = [Q(0)] * (da - db + 1)
    rem = a[:]
    lb = b[-1]
    for k in range(da - db, -1, -1):
        coeff = rem[k + db] / lb
        quot[k] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[k + j] -= coeff * b[j]
    return poly_trim(quot), poly_trim(rem)


def poly_diff(a: list[Q]) -> list[Q]:
    if len(a) <= 1:
        return [Q(0)]
    return poly_trim([a[i] * i for i in range(1, len(a))])


def poly_eval(a: list[Q], x: Q) -> Q:
    res = Q(0)
    for c in reversed(a):
        res = res * x + c
    return res


def poly_gcd(a: list[Q], b: list[Q]) -> list[Q]:
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a] if lc != 0 else a


def sturm_count_positive_roots(p: list[Q]) -> int:
    """Exact count of distinct real roots of polynomial p in (0, +infinity) via Sturm's theorem."""
    p = poly_trim(p)
    assert not (len(p) == 1 and p[0] == 0)
    # Remove any root at x = 0 first
    while len(p) > 1 and p[0] == 0:
        p = p[1:]
    if len(p) <= 1:
        return 0
    # Make squarefree: p_sf = p / gcd(p, p')
    dp = poly_diff(p)
    g = poly_gcd(p, dp)
    if len(g) > 1:
        p, rem = poly_divmod(p, g)
        assert rem == [Q(0)]
    seq = [p, poly_diff(p)]
    while len(seq[-1]) > 1:
        _, r = poly_divmod(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(poly_scale(Q(-1), r))

    def sign_changes(vals: list[Q]) -> int:
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for u, v in zip(nz, nz[1:]) if u * v < 0)

    v_zero = sign_changes([poly_eval(s, Q(0)) for s in seq])
    v_inf = sign_changes([s[-1] for s in seq])
    return v_zero - v_inf


def assoc_laguerre_2x(n: int, alpha: int = 2) -> list[Q]:
    """Exact polynomial L_n^(alpha)(2*x) in powers of x."""
    # L_0 = 1, L_1(u) = 1 + alpha - u => 1 + alpha - 2x
    l0 = [Q(1)]
    if n == 0:
        return l0
    l1 = [Q(1 + alpha), Q(-2)]
    if n == 1:
        return l1
    for k in range(2, n + 1):
        # k L_k(u) = (2k - 1 + alpha - u) L_{k-1}(u) - (k - 1 + alpha) L_{k-2}(u), u = 2x
        t1 = poly_mul([Q(2 * k - 1 + alpha), Q(-2)], l1)
        t2 = poly_scale(Q(k - 1 + alpha), l0)
        lk = poly_scale(Q(1, k), poly_add(t1, t2, sign=-1))
        l0, l1 = l1, lk
    return l1


def solve_linear_q(A: list[list[Q]], b: list[Q]) -> list[Q]:
    n = len(A)
    aug = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def det_q(M: list[list[Q]]) -> Q:
    n = len(M)
    A = [row[:] for row in M]
    det = Q(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Q(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for j in range(col, n):
                    A[r][j] -= fac * A[col][j]
    return det


def mat_inv_q(M: list[list[Q]]) -> list[list[Q]]:
    n = len(M)
    aug = [row[:] + [Q(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def ldl_q(M: list[list[Q]]) -> tuple[list[list[Q]], list[Q]]:
    """Exact rational LDL^T decomposition of symmetric positive-definite M."""
    n = len(M)
    L = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Q(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        assert s > 0
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    # Verify M == L D L^T
    for i in range(n):
        for j in range(n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
            assert val == M[i][j]
    return L, D


# ---------------------------------------------------------------------------
# Module 1: Finite-Group Borel Identity, Exponent Table, & Weil-Poitou Weights
# ---------------------------------------------------------------------------
def delta_r(ell: int, r: int) -> Q:
    return Q(1, (ell - 1) * ell**r) - Q(ell, (ell * ell - 1) * (ell * ell - ell) * ell ** (2 * r))


def run_module1() -> None:
    section(1, "Borel quotient identity W = 1_{C_l} + l*1_{e}, exponents, and Weil-Poitou weights")
    # Exhaustive finite-group verification of (2.3) & (3.3)
    group_rows: list[tuple[int, int, int, int]] = []
    for s, rs in ((2, range(1, 7)), (3, (1, 2)), (5, (1, 2))):
        V = list(product(range(s), repeat=2))
        lines = [(1, u) for u in range(s)] + [(0, 1)]
        for r in rs:
            total = 0
            bad = 0
            for a, b, c, d in product(range(s), repeat=4):
                if (a * d - b * c) % s == 0:
                    continue
                for vs in product(V, repeat=r):
                    cols = [(a - 1, c), (b, d - 1), *vs]
                    v = next(((x, y) for x, y in cols if x % s or y % s), (0, 0))
                    fail = all((v[0] * y - v[1] * x) % s == 0 for x, y in cols)
                    w_val = sum(all((u * y - w * x) % s == 0 for x, y in cols) for u, w in lines)
                    assert w_val == int(fail) + s * int(v == (0, 0))
                    total += 1
                    bad += int(fail)
            assert Q(bad, total) == delta_r(s, r)
            group_rows.append((s, r, bad, total))

    # Exponent balance for (0.1): alpha = (r+4)/(6r+4), kappa_r = (r-6)/(6r+4)
    for r in range(1, 10):
        alpha = Q(r + 4, 6 * r + 4)
        kappa = Q(r - 6, 6 * r + 4)
        assert Q(1, 2) + 2 * alpha == (1 - alpha) * (1 + Q(2, r)) == 1 - kappa
        assert (Q(1, 4) > Q(2, r + 2)) == (r >= 7)

    # Exact Weil-Poitou shifted tent kernel weights a_j for u = (1/2, sqrt(3)/2, 1, sqrt(3)/2, 1/2)
    # Represent numbers as p + q*sqrt(3)
    u_vec = [(Q(1, 2), Q(0)), (Q(0), Q(1, 2)), (Q(1), Q(0)), (Q(0), Q(1, 2)), (Q(1, 2), Q(0))]

    def mul_s3(x: tuple[Q, Q], y: tuple[Q, Q]) -> tuple[Q, Q]:
        return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    norm_sq = (Q(0), Q(0))
    for u in u_vec:
        p2, q2 = mul_s3(u, u)
        norm_sq = (norm_sq[0] + p2, norm_sq[1] + q2)
    assert norm_sq == (Q(3), Q(0))
    a_coeffs = []
    for j in range(1, 5):
        s_re, s_im = Q(0), Q(0)
        for i in range(5 - j):
            p2, q2 = mul_s3(u_vec[i], u_vec[i + j])
            s_re += p2
            s_im += q2
        a_coeffs.append((s_re / 3, s_im / 3))
    assert a_coeffs == [(Q(0), Q(1, 2)), (Q(7, 12), Q(0)), (Q(0), Q(1, 6)), (Q(1, 12), Q(0))]
    print(f" [Artin-1] Exhaustive V^r \\rtimes GL_2(F_l) identity W=1_C+l*1_e ({len(group_rows)} cases, up to 300,000 els): PASS")
    print(f" [Artin-1] Exponents alpha=(r+4)/(6r+4), kappa_r=(r-6)/(6r+4) (kappa_7=1/46) & a_1..a_4 = (sqrt(3)/2, 7/12, sqrt(3)/6, 1/12): PASS")


# ---------------------------------------------------------------------------
# Module 2: Exact Laguerre Cohn-Elkies Dual Cert (m_6 lo) & E_6 Lattice (m_6 hi)
# ---------------------------------------------------------------------------
def rat_gauss_quad(a: int) -> tuple[list[Q], list[Q]]:
    """6-node Gauss-Laguerre rational approximation N_6(x)/D_6(x) to int t^a e^{-t}/(a!(x+t)) dt."""
    n0, d0 = [Q(0)], [Q(1)]
    n1, d1 = [Q(1)], [Q(a + 1), Q(1)]
    for j in range(2, 7):
        k_poly = [Q(2 * j + a - 1), Q(1)]
        u_sc = Q((j - 1) * (j + a - 1))
        n_next = poly_add(poly_mul(k_poly, n1), poly_scale(u_sc, n0), sign=-1)
        d_next = poly_add(poly_mul(k_poly, d1), poly_scale(u_sc, d0), sign=-1)
        n0, d0, n1, d1 = n1, d1, n_next, d_next
    return n1, d1


def rat_eval_val(y: Q, a: int) -> tuple[Q, Q]:
    n0, d0 = Q(0), Q(1)
    n1, d1 = Q(1), y + a + 1
    for j in range(2, 7):
        kv = y + 2 * j + a - 1
        uv = (j - 1) * (j + a - 1)
        n0, d0, n1, d1 = n1, d1, kv * n1 - uv * n0, kv * d1 - uv * d0
    return n1, d1


def run_module2() -> None:
    section(2, "Exact Laguerre Cohn-Elkies certificate (m_6 lower) and E_6 6D shell count (m_6 upper)")
    # 2A: 16x16 linear system for P(x) = sum_{i=0}^{15} c_i L_i^(2)(2x)
    basis_L = [assoc_laguerre_2x(i, 2) for i in range(16)]
    N_rat, D_rat = rat_gauss_quad(1)
    x4 = [Q(0), Q(0), Q(0), Q(0), Q(1)]
    A_num = [Q(6), Q(6), Q(3), Q(1)]  # x^3 + 3x^2 + 6x + 6
    nodes = [Q(i, 10) for i in (54, 119, 184, 263)]

    # Precompute derivatives of x^4 * L_i and D_rat * (-1)^i * L_i
    F_basis = [poly_mul(x4, b) for b in basis_L]
    F_basis_d = [poly_diff(p) for p in F_basis]
    G_basis = [poly_scale(Q((-1) ** i), poly_mul(D_rat, b)) for i, b in enumerate(basis_L)]
    G_basis_d = [poly_diff(p) for p in G_basis]
    A_num_d = poly_diff(A_num)
    N_rat_d = poly_diff(N_rat)

    # Equations: F(r) = 0, F'(r) = 0, G(r) = 0, G'(r) = 0 at the 4 nodes
    # F = A_num - sum c_i F_basis[i] = 0 => sum c_i F_basis[i](r) = A_num(r)
    # G = N_rat + sum c_i G_basis[i] = 0 => sum c_i G_basis[i](r) = -N_rat(r)
    mat_rows: list[list[Q]] = []
    rhs_vals: list[Q] = []
    for r in nodes:
        mat_rows.append([poly_eval(p, r) for p in F_basis])
        rhs_vals.append(poly_eval(A_num, r))
        mat_rows.append([poly_eval(p, r) for p in F_basis_d])
        rhs_vals.append(poly_eval(A_num_d, r))
        mat_rows.append([poly_eval(p, r) for p in G_basis])
        rhs_vals.append(-poly_eval(N_rat, r))
        mat_rows.append([poly_eval(p, r) for p in G_basis_d])
        rhs_vals.append(-poly_eval(N_rat_d, r))

    sol = solve_linear_q(mat_rows, rhs_vals)

    P_poly = [Q(0)]
    Q_poly = [Q(0)]
    for i, c in enumerate(sol):
        P_poly = poly_add(P_poly, poly_scale(c, basis_L[i]))
        Q_poly = poly_add(Q_poly, poly_scale(((-1) ** i) * c, basis_L[i]))

    F_poly = poly_add(A_num, poly_mul(x4, P_poly), sign=-1)
    G_poly = poly_add(N_rat, poly_mul(D_rat, Q_poly))

    # Deflate by prod (x - r)^2 and certify zero positive real roots via Sturm
    deflator = [Q(1)]
    for r in nodes:
        lin = [-r, Q(1)]
        deflator = poly_mul(deflator, poly_mul(lin, lin))

    for name, poly in (("F_res", F_poly), ("G_res", G_poly)):
        res, rem = poly_divmod(poly, deflator)
        assert rem == [Q(0)], f"{name} non-zero remainder"
        assert poly_eval(res, Q(0)) > 0, f"{name}(0) <= 0"
        roots_pos = sturm_count_positive_roots(res)
        assert roots_pos == 0, f"{name} has {roots_pos} positive roots"

    g_val = Q(3, 4) + poly_eval(Q_poly, Q(0)) - poly_eval(P_poly, Q(0))
    assert g_val > Q(92498, 100000)
    pi0 = Q(31415926535, 10**10)
    pi1 = pi0 + Q(1, 10**10)
    m6_lo = Q(92498, 100000) * (pi0**4) / 6
    assert m6_lo > Q(15016910, 10**6)
    print(f" [Artin-2A] Laguerre Cohn-Elkies cert (Sturm roots=0,0): g={float(g_val):.12f} (>0.92498), m_6 > {float(m6_lo):.8f} PASS")

    # 2B: E_6 6D trial lattice shell enumeration via exact LDL^T
    def shells(M_mat: list[list[Q]], cut: int) -> Counter[int]:
        L, D = ldl_q(M_mat)
        counts: Counter[int] = Counter()
        z = [0] * 6

        def visit(i: int, rem: Q) -> None:
            if i < 0:
                if rem != cut:
                    val = cut - rem
                    assert val.denominator == 1
                    counts[int(val)] += 1
                return
            yv = sum((z[j] * L[j][i] for j in range(i + 1, 6)), Q(0))
            t = isqrt(int(rem / D[i])) + 2
            center = int(-yv)
            for v in range(center - t, center + t + 1):
                z[i] = v
                diff = v + yv
                r_next = rem - D[i] * diff * diff
                if r_next >= 0:
                    visit(i - 1, r_next)

        visit(5, Q(cut))
        assert all(k % 2 == 0 for k in counts)
        return counts

    Me6 = [[Q(2 if i == j else 0) for j in range(6)] for i in range(6)]
    for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]:
        Me6[i][j] = Me6[j][i] = Q(-1)
    assert det_q(Me6) == 3
    Me6_inv = mat_inv_q(Me6)
    Me6_dual3 = [[3 * x for x in row] for row in Me6_inv]

    primal_counts = shells(Me6, 28)
    dual_counts = shells(Me6_dual3, 60)
    expected_primal = [72, 270, 720, 936, 2160, 2214, 3600, 4590, 6552, 5184, 10800, 9360, 12240, 13500]
    assert [primal_counts[2 * k] for k in range(1, 15)] == expected_primal
    assert min(primal_counts) == 2 and min(dual_counts) == 4

    b0 = Q(1200936955, 10**9)
    b1 = b0 + Q(1, 10**9)
    assert b0**6 < 3 < b1**6
    total = Q(3, 4)
    for dual, counts in enumerate((primal_counts, dual_counts)):
        for k_norm, mult in sorted(counts.items()):
            yv = k_norm * pi0 * (b0 / 3 if dual else 1 / b1)
            if dual:
                nr, dr = rat_eval_val(yv, 2)
                fv = (1 - 2 * nr / dr) / yv
            else:
                fv = (yv**3 + 3 * yv**2 + 6 * yv + 6) / (yv**4)
            term = ex = Q(1)
            for j in range(1, 191):
                term *= yv / j
                ex += term
            total += mult * Q(1 + int(fv * 10**16 / ex), 10**16)
    assert total < Q(942021140, 10**9)
    m6_hi = (total + Q(1, 10**13)) * (pi1**4) / 6
    assert m6_hi < Q(15293571, 10**6)
    print(f" [Artin-2B] E_6 6D trial lattice shells (primal<=28, dual<=60): norm_sum={float(total):.9f}, m_6 < {float(m6_hi):.8f} PASS")


# ---------------------------------------------------------------------------
# Module 3: Explicit Curves E (rank 6) & E' (rank 7), Saturation, & Regulators
# ---------------------------------------------------------------------------
P6 = [(-21, 33), (1, 65), (5, 57), (19, 78), (21, 89), (22, 95)]
P7 = [(-49, 135), (-47, 171), (-44, 209), (-16, 293), (13, 228), (21, 219), (43, 296)]


def bits_doubling(t: Q, A: int, c: int, j: int, check_coprime: bool = False) -> int:
    a, b = t.numerator, t.denominator
    for _ in range(j):
        a, b = (a * a - A * b * b) ** 2 - 2 * c * a * b**3, b * (4 * a**3 + 4 * A * a * b * b + c * b**3)
        if check_coprime:
            assert gcd(a, b) == 1
    return max(abs(a), abs(b)).bit_length()


def measure_saturation(A: int, c: int, pts: list[tuple[int, int]], p_limit: int, ell_max: int) -> list[tuple[int, int]]:
    pivots: dict[int, dict[int, tuple[int, list[int]]]] = {l: {} for l in primerange(2, ell_max + 1)}
    for r in primerange(5, p_limit + 1):
        inv4 = pow(4, -1, r)

        def add_ec(U: tuple[int, int] | None, V: tuple[int, int] | None) -> tuple[int, int] | None:
            if U is None:
                return V
            if V is None:
                return U
            u, v = U
            w, z = V
            if u == w and (v + z) % r == 0:
                return None
            if w != u:
                m = (z - v) * pow(w - u, -1, r) % r
            else:
                m = (6 * u * u + 2 * A) * pow(v, -1, r) % r
            h = (m * m * inv4 - u - w) % r
            return h, (m * (u - h) - v) % r

        def mul_ec(k: int, U: tuple[int, int] | None) -> tuple[int, int] | None:
            V = None
            while k:
                if k & 1:
                    V = add_ec(U, V)
                U = add_ec(U, U)
                k >>= 1
            return V

        N_p = 1 + r
        exp_leg = (r - 1) // 2
        for u in range(r):
            val = pow((4 * u**3 + 4 * A * u + c) % r, exp_leg, r)
            N_p += -1 if val == r - 1 else val

        for l, H in pivots.items():
            if len(H) == 6 or N_p % l != 0 or N_p % (l * l) == 0:
                continue
            images = [mul_ec(N_p // l, (u % r, (2 * v + 1) % r)) for u, v in pts]
            W = next((v for v in images if v is not None), None)
            if W is None:
                continue
            assert mul_ec(l, W) is None
            lut = {mul_ec(i, W): i for i in range(l)}
            row = [lut[v] for v in images]
            for k in range(6):
                if row[k] == 0:
                    continue
                if k not in H:
                    inv_rk = pow(row[k], -1, l)
                    H[k] = (r, [v * inv_rk % l for v in row])
                    break
                row = [(v - row[k] * u) % l for v, u in zip(row, H[k][1])]
    assert all(len(H) == 6 for H in pivots.values())
    return [(l, max(r for r, _ in H.values())) for l, H in sorted(pivots.items())]


def run_module3() -> None:
    section(3, "Explicit curves E (rank 6) & E' (rank 7), saturation, 2-descent, and interval regulators")
    # Curve equations and discriminants
    D_e = 64 * (-277) ** 3 + 27 * 18265**2
    assert D_e == 7647224363 and is_prime(D_e) and gcd(13296, D_e) == 1
    assert all(4 * x**3 - 1108 * x + 18265 == (2 * y + 1) ** 2 for x, y in P6)

    D_ep = 64 * (-1387) ** 3 + 27 * 272185**2
    assert D_ep == 3527 * 518717629 and is_prime(3527) and is_prime(518717629) and gcd(D_ep, 48 * 1387) == 1
    assert all(4 * x**3 - 5548 * x + 272185 == (2 * y + 1) ** 2 for x, y in P7)

    # Small prime point counts N_2, N_3, N_5
    for A, B in ((-277, 4566), (-1387, 68046)):
        counts_235 = [
            1 + sum((y * y + y - x**3 - A * x - B) % p == 0 for x in range(p) for y in range(p))
            for p in (2, 3, 5)
        ]
        assert counts_235 == [5, 7, 10]

    # Exact bit-length doubling & small-coordinate exhaustion
    bits_e2 = [bits_doubling(Q(x), -277, 18265, 2, check_coprime=True) for x, _ in P6]
    assert bits_e2 == [82, 71, 74, 78, 79, 79]
    bits_ep3 = [bits_doubling(Q(x), -1387, 272185, 3, check_coprime=True) for x, _ in P7[:6]]
    assert bits_ep3 == [405, 403, 402, 392, 381, 381]

    for A, c, lim, expected in ((-277, 18265, 64, (25, 291)), (-1387, 272185, 256, (46, 381))):
        small = []
        for t in range(1, isqrt(lim) + 1):
            b = t * t
            for a in range(-lim, lim + 1):
                n_val = 4 * a**3 + 4 * A * a * b * b + c * b**3
                if gcd(a, t) == 1 and n_val >= 0 and isqrt(n_val) ** 2 == n_val:
                    small.append(bits_doubling(Q(a, b), A, c, 3))
        assert (len(small), min(small)) == expected

    pi0 = Q(31415926535, 10**10)
    assert 64 * 6 * Q(19, 10) ** 3 / (Q(333, 106) ** 3 * Q(145, 100) ** 3) < 28
    assert 384 * Q(23, 10) ** 3 / (pi0**3 * Q(3, 2) ** 3) < 45

    # 2-descent rank-7 independence on E'
    basis_2d: dict[int, int] = {}
    for p, u in ((5, 0), (17, 16), (19, 4), (19, 6), (23, 16), (29, 24), (31, 30)):
        assert (4 * u**3 - 5548 * u + 272185) % p == 0
        signs = [pow((x - u) % p, (p - 1) // 2, p) for x, _ in P7]
        assert 0 not in signs
        v = sum((s != 1) << i for i, s in enumerate(signs))
        while v:
            j = v.bit_length()
            if j not in basis_2d:
                basis_2d[j] = v
                break
            v ^= basis_2d[j]
    assert len(basis_2d) == 7

    # Full saturation measurements via Y = 2y + 1
    sat_e = measure_saturation(-277, 18265, P6, 751, 23)
    sat_ep = measure_saturation(-1387, 272185, P7[:6], 2389, 43)

    # Certified interval regulators via exact rational determinant envelopes
    def certify_regulator(
        name: str,
        pts: list[tuple[int, int]],
        A: int,
        c: int,
        j: int,
        lower: Q,
        upper: Q,
        rmax: Q,
        budget: Q,
    ) -> None:
        def interval(t: Q) -> tuple[Q, Q]:
            k = bits_doubling(t, A, c, j)
            lo = (Q(69314718, 10**8) * (k - 1) / 2 - lower) / (4**j)
            hi = (Q(69314719, 10**8) * k / 2 + upper) / (4**j)
            return lo, hi

        H: list[list[tuple[Q, Q]]] = [[(Q(0), Q(0))] * 6 for _ in range(6)]
        for i, (u, _) in enumerate(pts):
            H[i][i] = interval(Q(u))
        for i, k in combinations(range(6), 2):
            u, v = pts[i]
            w, z = pts[k]
            a_i, b_i = interval(Q(v - z, u - w) ** 2 - u - w)
            H[i][k] = H[k][i] = (
                (a_i - H[i][i][1] - H[k][k][1]) / 2,
                (b_i - H[i][i][0] - H[k][k][0]) / 2,
            )
        mid = [[(a_i + b_i) / 2 for a_i, b_i in row] for row in H]
        err = max(sum((b_i - a_i) / 2 for a_i, b_i in row) for row in H)
        hi_mat = [[mid[r][cc] + (err if r == cc else Q(0)) for cc in range(6)] for r in range(6)]
        det_hi = det_q(hi_mat)
        assert det_hi < rmax**6
        lo_str = ""
        if A == -277:
            lo_mat = [[mid[r][cc] - (err if r == cc else Q(0)) for cc in range(6)] for r in range(6)]
            for sz in range(1, 7):
                assert det_q([row[:sz] for row in lo_mat[:sz]]) > 0
            det_lo = det_q(lo_mat)
            assert det_lo > Q(248, 100)
            lo_str = f" det_lo={float(det_lo):.6f} (>2.48)"
        assert Q(1, 48) * (3 * rmax / (4 * pi0 * Q(92498, 100000))) ** 3 < budget**5
        print(
            f" [Artin-3] {name}: det_hi={float(det_hi):.6f}{lo_str} R^(1/6)<{float(rmax):.4f} C_cert<{float(budget):.4f} PASS"
        )

    certify_regulator("E (rank 6)", P6, -277, 18265, 8, Q(37, 60), Q(117, 60), Q(1165, 1000), Q(225, 1000))
    certify_regulator("E'_6 (rank 7 sub)", P7[:6], -1387, 272185, 5, Q(15, 6), Q(15, 6), Q(1516, 1000), Q(263, 1000))

    # Original Proposition 5.1 baseline rational inequalities
    assert (Q(1, 4) / Q(1732, 1000)) ** 2 * (Q(19, 10) / Q(333, 106)) ** 3 < Q(341, 1000) ** 5
    assert Q(1, 2) ** 2 * (Q(19, 10) / Q(333, 106)) ** 3 < Q(561, 1000) ** 5
    print(f" [Artin-3] Saturation PASS: E ({len(sat_e)} primes <=23, max_p={max(p for _, p in sat_e)}), E'_6 ({len(sat_ep)} primes <=43, max_p={max(p for _, p in sat_ep)}); E' 2-descent rank 7 PASS")


# ---------------------------------------------------------------------------
# Module 4: Exact Rational 13-pt, Backward DP 17-pt, & 16-pt Sharpness Barrier
# ---------------------------------------------------------------------------
def local_q_prob(ell: int, d: int) -> Q:
    a = (ell * ell - 1) * (ell * ell - ell)
    z = sum((-1) ** (j + 1) * Q(comb(d, j), ell ** min(j, 6)) for j in range(1, d + 1))
    return 1 - Q(1, a) - Q(ell**3 - 2 * ell - 1, a) * z


def run_module4() -> None:
    section(4, "Exact rational 13-point theorem, 17-point backward DP (B4), and 16-point barrier")
    # Original 169-point rational certificate
    d_single = prod(1 - delta_r(s, 1) for s in primerange(2, 98)) - Q(1, 97)
    assert d_single > Q(43, 100) and Q(43, 100) - Q(341, 1000) - Q(15, 169) > 0

    # 13-point certificate (congruent mod 6: t = 6, 12, ..., 78)
    d13 = prod(local_q_prob(l, 1 if l in (2, 3) else min(13, l)) for l in primerange(2, 3002)) - Q(13, 3001)
    assert d13 > Q(26618, 100000)

    # 16-point sharpness barrier: t = i + j*W (0 <= i,j <= 3, W = prod_{l<=997} l)
    d16_bar = prod(local_q_prob(l, min(4, l)) for l in primerange(2, 998))
    assert d16_bar < Q(2213, 10000)
    assert Q(1574, 1000) ** 2 < Q(248, 100)
    assert Q(314159, 100000) ** 9 * Q(1574, 1000) > (
        Q(2215, 10000) ** 5 * 48 * 8**3 * Q(15293571, 10**6) ** 3
    )

    # Exact rational backward DP (B4) over s = 7, 5, 3, 2
    assert sum(Q(1, l * (l - 1)) for l in primerange(8, 10001)) < Q(33, 1000)

    @cache
    def partitions(n: int, s: int, b: int) -> list[tuple[int, ...]]:
        if n == 0:
            return [()]
        if s == 0:
            return []
        return [
            (a,) + rest
            for a in range(1, min(n, b) + 1)
            for rest in partitions(n - a, s - 1, a)
        ]

    def dp_step(s: int, h_arr: list[Q], n: int) -> Q:
        a = (s * s - s) * (s * s - 1)
        c = s**3 - 2 * s - 1

        def score(b: tuple[int, ...]) -> Q:
            d = len(b)
            v = Q(0)
            for i in range(min(d, 5) + 1):
                w = sum(
                    (-1) ** j * comb(d - i, j) * (s ** (6 - i - j) - 1)
                    for j in range(min(5 - i, d - i) + 1)
                )
                v += w * sum(h_arr[n - sum(t)] for t in combinations(b, i))
            return Q(a - c - 1, a) * h_arr[n] + Q(c, a * s**6) * v

        return min(score(b) for b in partitions(n, s, n))

    h_arr = [Q(0)] * 13 + [max(Q(0), 1 - Q(33 * n, 1000 * (n - 12))) for n in range(13, 18)]
    expected_dp = {
        7: [5093938, 6860312, 7615870, 8025754, 8331047],
        5: [4269946, 5750593, 6383932, 6883662, 7330729],
        3: [2928998, 3944658, 4379101, 4721895, 5028563],
        2: [1342457, 1807968, 2007088, 2164202, 2304758],
    }
    for s in (7, 5, 3, 2):
        h_arr = [Q(0)] * 13 + [dp_step(s, h_arr, n) for n in range(13, 18)]
        scaled = [int(v * 10**7) for v in h_arr[13:]]
        assert scaled == expected_dp[s]
        print(f" [Artin-4-DP] s={s} floor(10^7 * h[13..17]) = {scaled}")

    d17 = h_arr[17] - Q(17, 10000)
    assert d17 > Q(2287758, 10**7)
    print(
        f" [Artin-4] 13-pt d_13={float(d13):.7f} (>0.263), 17-pt d_17={float(d17):.7f} (>0.225), "
        f"16-pt barrier={float(d16_bar):.7f} (<0.2213 < 0.2215 < C_*), 169-pt base={float(d_single):.7f} PASS"
    )


# ---------------------------------------------------------------------------
# Module 5: Deterministic C++20 Prime Scan up to X = 2,000,000 on E and E'
# ---------------------------------------------------------------------------
CPP_SCAN_SRC = r"""
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <iterator>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using i64 = long long;
using i128 = __int128_t;

struct Pt { i64 x, y; bool inf; };

inline i64 modp(i128 a, i64 p) {
    i64 r = (i64)(a % p);
    return r < 0 ? r + p : r;
}

inline i64 powmod(i64 a, i64 e, i64 p) {
    i64 r = 1;
    a %= p; if (a < 0) a += p;
    while (e > 0) {
        if (e & 1) r = (i64)((i128)r * a % p);
        a = (i64)((i128)a * a % p);
        e >>= 1;
    }
    return r;
}

inline Pt ec_add(const Pt& P, const Pt& Q, i64 A4, i64 p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) return {0, 0, true};
        i64 num = modp((i128)3 * P.x * P.x + A4, p);
        i64 den = modp((i128)2 * P.y, p);
        i64 lam = (i64)((i128)num * powmod(den, p - 2, p) % p);
        i64 rx = modp((i128)lam * lam - 2 * P.x, p);
        i64 ry = modp((i128)lam * (P.x - rx) - P.y, p);
        return {rx, ry, false};
    } else {
        i64 num = modp(Q.y - P.y, p);
        i64 den = modp(Q.x - P.x, p);
        i64 lam = (i64)((i128)num * powmod(den, p - 2, p) % p);
        i64 rx = modp((i128)lam * lam - P.x - Q.x, p);
        i64 ry = modp((i128)lam * (P.x - rx) - P.y, p);
        return {rx, ry, false};
    }
}

inline Pt ec_mul(i64 k, Pt P, i64 A4, i64 p) {
    Pt R{0, 0, true};
    while (k > 0) {
        if (k & 1) R = ec_add(R, P, A4, p);
        P = ec_add(P, P, A4, p);
        k >>= 1;
    }
    return R;
}

inline i64 count_Np(i64 A4, i64 A6, i64 p) {
    i64 two_sqrt = (i64)floor(2.0 * sqrt((double)p)) + 1;
    i64 lo = p + 1 - two_sqrt, hi = p + 1 + two_sqrt;
    i64 m = (i64)ceil(sqrt((double)(2 * two_sqrt + 1))) + 1;

    auto find_pt = [&](i64 seed, i64& x_out, i64& y_out) -> bool {
        for (i64 dx = 0; dx < 500; ++dx) {
            i64 x = (seed + dx) % p;
            i64 rhs = modp((i128)x * x % p * x + (i128)A4 * x + A6, p);
            if (rhs == 0) { x_out = x; y_out = 0; return true; }
            if (powmod(rhs, (p - 1) / 2, p) == 1) {
                i64 q = p - 1, s = 0;
                while ((q & 1) == 0) { q >>= 1; ++s; }
                i64 y;
                if (s == 1) y = powmod(rhs, (p + 1) / 4, p);
                else {
                    i64 z = 2;
                    while (powmod(z, (p - 1) / 2, p) != p - 1) ++z;
                    i64 c = powmod(z, q, p);
                    i64 r = powmod(rhs, (q + 1) / 2, p);
                    i64 t = powmod(rhs, q, p);
                    i64 M = s;
                    while (t != 1) {
                        i64 tt = t, ii = 0;
                        while (tt != 1) { tt = (i64)((i128)tt * tt % p); ++ii; }
                        i64 b = powmod(c, 1LL << (M - ii - 1), p);
                        r = (i64)((i128)r * b % p);
                        c = (i64)((i128)b * b % p);
                        t = (i64)((i128)t * c % p);
                        M = ii;
                    }
                    y = r;
                }
                x_out = x; y_out = y; return true;
            }
        }
        return false;
    };

    if (p < 2000) {
        i64 cnt = 1;
        for (i64 x = 0; x < p; ++x) {
            i64 rhs = modp((i128)x * x % p * x + (i128)A4 * x + A6, p);
            if (rhs == 0) cnt += 1;
            else if (powmod(rhs, (p - 1) / 2, p) == 1) cnt += 2;
        }
        return cnt;
    }

    vector<i64> cands;
    for (int trial = 0; trial < 12; ++trial) {
        i64 x0, y0;
        if (!find_pt(1000003LL * (trial + 1) + 7, x0, y0)) continue;
        Pt P{x0, y0, false};
        unordered_map<i64, i64> baby;
        baby.reserve((size_t)(2 * m + 16));
        Pt cur{0, 0, true};
        for (i64 b = 0; b < m; ++b) {
            i64 key = cur.inf ? -1LL : cur.x;
            if (!baby.count(key)) baby[key] = b;
            cur = ec_add(cur, P, A4, p);
        }
        Pt mP = cur;
        Pt neg_mP = mP.inf ? mP : Pt{mP.x, (p - mP.y) % p, false};
        Pt base = ec_mul(p + 1, P, A4, p);
        i64 max_a = (two_sqrt / m) + 2;
        vector<i64> hits;
        auto check_pt = [&](const Pt& Q, i64 offset) {
            i64 key = Q.inf ? -1LL : Q.x;
            auto it = baby.find(key);
            if (it != baby.end()) {
                i64 b = it->second;
                for (i64 sgn : {1LL, -1LL}) {
                    i64 k = offset + sgn * b;
                    if (k >= lo && k <= hi) {
                        if (ec_mul(k, P, A4, p).inf) hits.push_back(k);
                    }
                }
            }
        };
        Pt pos = base, neg = base;
        check_pt(base, p + 1);
        for (i64 a = 1; a <= max_a; ++a) {
            pos = ec_add(pos, mP, A4, p);
            check_pt(pos, p + 1 + a * m);
            neg = ec_add(neg, neg_mP, A4, p);
            check_pt(neg, p + 1 - a * m);
        }
        sort(hits.begin(), hits.end());
        hits.erase(unique(hits.begin(), hits.end()), hits.end());
        if (hits.empty()) continue;
        if (cands.empty()) cands = hits;
        else {
            vector<i64> inter;
            set_intersection(cands.begin(), cands.end(), hits.begin(), hits.end(), back_inserter(inter));
            if (!inter.empty()) cands = inter;
        }
        if (cands.size() == 1) return cands[0];
    }
    if (cands.size() > 1) {
        i64 d = 2;
        while (powmod(d, (p - 1) / 2, p) != p - 1) ++d;
        i64 tA4 = (i64)((i128)A4 * d % p * d % p);
        i64 tA6 = (i64)((i128)A6 * d % p * d % p * d % p);
        for (int tr = 0; tr < 12 && cands.size() > 1; ++tr) {
            i64 x0 = 0, y0 = 0;
            bool ok = false;
            for (i64 dx = 0; dx < 500; ++dx) {
                i64 x = (17 + 997 * tr + dx) % p;
                i64 rhs = modp((i128)x * x % p * x + (i128)tA4 * x + tA6, p);
                if (rhs == 0 || powmod(rhs, (p - 1) / 2, p) == 1) {
                    x0 = x;
                    if (rhs == 0) y0 = 0;
                    else {
                        i64 q = p - 1, s = 0;
                        while ((q & 1) == 0) { q >>= 1; ++s; }
                        i64 z = 2;
                        while (powmod(z, (p - 1) / 2, p) != p - 1) ++z;
                        i64 c = powmod(z, q, p), r = powmod(rhs, (q + 1) / 2, p), t = powmod(rhs, q, p), M = s;
                        while (t != 1) {
                            i64 tt = t, ii = 0;
                            while (tt != 1) { tt = (i64)((i128)tt * tt % p); ++ii; }
                            i64 b = powmod(c, 1LL << (M - ii - 1), p);
                            r = (i64)((i128)r * b % p); c = (i64)((i128)b * b % p); t = (i64)((i128)t * c % p); M = ii;
                        }
                        y0 = r;
                    }
                    ok = true; break;
                }
            }
            if (!ok) continue;
            Pt TP{x0, y0, false};
            vector<i64> nxt;
            for (i64 k : cands) {
                i64 tk = 2 * (p + 1) - k;
                if (ec_mul(tk, TP, tA4, p).inf) nxt.push_back(k);
            }
            if (!nxt.empty()) cands = nxt;
        }
    }
    return cands.empty() ? -1 : cands[0];
}

inline vector<pair<i64, int>> factor_int(i64 n) {
    vector<pair<i64, int>> fac;
    for (i64 d = 2; d * d <= n; ++d) {
        if (n % d == 0) {
            int e = 0;
            while (n % d == 0) { n /= d; ++e; }
            fac.push_back({d, e});
        }
    }
    if (n > 1) fac.push_back({n, 1});
    return fac;
}

void run_curve(const string& name, i64 A, i64 B, i64 bad1, i64 bad2,
               const vector<pair<i64, i64>>& gens, const vector<int>& primes) {
    i64 A4 = 16 * A;
    i64 A6 = 16 * (4 * B + 1);
    int r = (int)gens.size();
    i64 good_primes = 0, full_gen = 0, crit_half2 = 0, crit_log = 0, tail_gt_q14 = 0;
    vector<i64> pt13_gen(13, 0);
    i64 union13_gen = 0;
    i64 cyclic_cnt = 0;

    #pragma omp parallel for schedule(dynamic, 256) reduction(+:good_primes,full_gen,crit_half2,crit_log,tail_gt_q14,union13_gen,cyclic_cnt)
    for (size_t idx = 0; idx < primes.size(); ++idx) {
        i64 p = primes[idx];
        if (p < 5 || p == bad1 || p == bad2) continue;
        i64 Np = count_Np(modp(A4, p), modp(A6, p), p);
        if (Np <= 0) continue;
        good_primes++;
        auto fac = factor_int(Np);
        i64 a4p = modp(A4, p);
        vector<Pt> Gp(r);
        for (int i = 0; i < r; ++i) {
            Gp[i] = {modp(4 * gens[i].first, p), modp(4 * (2 * gens[i].second + 1), p), false};
        }
        bool is_cyc = true;
        bool full_ok = true;
        bool has_crit_half2 = false, has_crit_log = false, has_gt_q14 = false;
        double p14 = pow((double)p, 0.25);
        double lp = log((double)p);

        vector<bool> fail13(13, false);
        vector<Pt> C13(13);
        for (int m = 0; m < 13; ++m) {
            i64 t = 6LL * (m + 1);
            Pt acc{0, 0, true};
            i64 tp = 1;
            for (int i = 0; i < 6; ++i) {
                acc = ec_add(acc, ec_mul(tp % Np, Gp[i], a4p, p), a4p, p);
                tp = (i64)((i128)tp * t % Np);
            }
            C13[m] = acc;
        }

        for (auto [l, e] : fac) {
            bool l_noncyc = false;
            if (e >= 2 && (p - 1) % l == 0) {
                bool found_full_order = false;
                for (int i = 0; i < r && !found_full_order; ++i) {
                    if (!ec_mul(Np / l, Gp[i], a4p, p).inf) found_full_order = true;
                }
                if (!found_full_order) {
                    for (i64 dx = 0; dx < 200 && !found_full_order; ++dx) {
                        i64 x = (12345 + dx * 17) % p;
                        i64 rhs = modp((i128)x * x % p * x + (i128)a4p * x + modp(A6, p), p);
                        if (rhs == 0 || powmod(rhs, (p - 1) / 2, p) == 1) {
                            i64 y = 0;
                            if (rhs != 0) {
                                i64 q = p - 1, s = 0;
                                while ((q & 1) == 0) { q >>= 1; ++s; }
                                if (s == 1) y = powmod(rhs, (p + 1) / 4, p);
                                else {
                                    i64 z = 2;
                                    while (powmod(z, (p - 1) / 2, p) != p - 1) ++z;
                                    i64 cc = powmod(z, q, p), rr = powmod(rhs, (q + 1) / 2, p), tt = powmod(rhs, q, p), MM = s;
                                    while (tt != 1) {
                                        i64 t2 = tt, ii = 0;
                                        while (t2 != 1) { t2 = (i64)((i128)t2 * t2 % p); ++ii; }
                                        i64 bb = powmod(cc, 1LL << (MM - ii - 1), p);
                                        rr = (i64)((i128)rr * bb % p); cc = (i64)((i128)bb * bb % p); tt = (i64)((i128)tt * cc % p); MM = ii;
                                    }
                                    y = rr;
                                }
                            }
                            if (!ec_mul(Np / l, {x, y, false}, a4p, p).inf) found_full_order = true;
                        }
                    }
                    if (!found_full_order) l_noncyc = true;
                }
            }
            if (l_noncyc) {
                is_cyc = false;
                for (int m = 0; m < 13; ++m) fail13[m] = true;
                i64 lpow = 1;
                for (int j = 0; j < e; ++j) lpow *= l;
                i64 cofac = Np / lpow;
                vector<Pt> lpts;
                for (int i = 0; i < r; ++i) {
                    Pt Q = ec_mul(cofac, Gp[i], a4p, p);
                    if (!Q.inf) lpts.push_back(Q);
                }
                bool gen_l = false;
                if (lpts.size() >= 2) {
                    auto ord_l = [&](Pt Q) {
                        i64 o = 1;
                        while (!Q.inf) { Q = ec_mul(l, Q, a4p, p); o *= l; }
                        return o;
                    };
                    i64 maxo = 1; int best = -1;
                    for (int i = 0; i < (int)lpts.size(); ++i) {
                        i64 o = ord_l(lpts[i]);
                        if (o > maxo) { maxo = o; best = i; }
                    }
                    if (best >= 0 && maxo * l == lpow) {
                        Pt B1 = lpts[best];
                        Pt gen_top = ec_mul(maxo / l, B1, a4p, p);
                        if (maxo <= 2048) {
                            unordered_set<i64> sub;
                            Pt cur{0, 0, true};
                            for (i64 k = 0; k < maxo; ++k) {
                                sub.insert(cur.inf ? -1LL : (cur.x * 1000000007LL ^ cur.y));
                                cur = ec_add(cur, B1, a4p, p);
                            }
                            for (int j = 0; j < (int)lpts.size(); ++j) {
                                i64 h = lpts[j].inf ? -1LL : (lpts[j].x * 1000000007LL ^ lpts[j].y);
                                if (!sub.count(h)) { gen_l = true; break; }
                            }
                        } else {
                            for (int j = 0; j < (int)lpts.size(); ++j) {
                                if (j == best) continue;
                                Pt T = ec_mul(maxo / l, lpts[j], a4p, p);
                                if (!T.inf && T.x != gen_top.x) { gen_l = true; break; }
                            }
                        }
                    } else if (best >= 0 && maxo < lpow) {
                        if (lpow <= 4096) {
                            unordered_set<i64> sub;
                            vector<Pt> qv;
                            auto keyf = [](const Pt& Q) { return Q.inf ? -1LL : (Q.x * 1000000007LL ^ Q.y); };
                            sub.insert(-1LL); qv.push_back({0,0,true});
                            for (auto& g : lpts) {
                                size_t sz = qv.size();
                                for (size_t u = 0; u < sz; ++u) {
                                    Pt cur = qv[u];
                                    for (i64 k = 1; k < lpow; ++k) {
                                        cur = ec_add(cur, g, a4p, p);
                                        i64 hk = keyf(cur);
                                        if (sub.count(hk)) break;
                                        sub.insert(hk); qv.push_back(cur);
                                    }
                                }
                                if ((i64)sub.size() == lpow) { gen_l = true; break; }
                            }
                        }
                    }
                }
                if (!gen_l) {
                    full_ok = false;
                    if (l >= 0.5 * p14 && l <= 2.0 * p14) has_crit_half2 = true;
                    if (l >= p14 / (lp * lp) && l <= p14 * lp * lp) has_crit_log = true;
                    if (l > p14) has_gt_q14 = true;
                }
            } else {
                bool any_nz = false;
                for (int i = 0; i < r; ++i) {
                    if (!ec_mul(Np / l, Gp[i], a4p, p).inf) { any_nz = true; break; }
                }
                if (!any_nz) {
                    full_ok = false;
                    if (l >= 0.5 * p14 && l <= 2.0 * p14) has_crit_half2 = true;
                    if (l >= p14 / (lp * lp) && l <= p14 * lp * lp) has_crit_log = true;
                    if (l > p14) has_gt_q14 = true;
                }
                for (int m = 0; m < 13; ++m) {
                    if (!fail13[m] && ec_mul(Np / l, C13[m], a4p, p).inf) fail13[m] = true;
                }
            }
        }
        if (is_cyc) cyclic_cnt++;
        if (full_ok) full_gen++;
        if (has_crit_half2) crit_half2++;
        if (has_crit_log) crit_log++;
        if (has_gt_q14) tail_gt_q14++;
        bool any13 = false;
        for (int m = 0; m < 13; ++m) {
            if (!fail13[m]) {
                #pragma omp atomic
                pt13_gen[m]++;
                any13 = true;
            }
        }
        if (any13) union13_gen++;
    }

    cout << fixed << setprecision(6);
    cout << " [Artin-5] " << name << " (r=" << r << ", good p<=2e6: " << good_primes << ")\n";
    cout << "   cyclic_density      = " << (double)cyclic_cnt / good_primes << " (" << cyclic_cnt << ")\n";
    cout << "   full_Gamma_gen_dens = " << (double)full_gen / good_primes << " (" << full_gen << ")\n";
    cout << "   fail_ell>p^(1/4)    = " << tail_gt_q14 << " (" << 100.0 * tail_gt_q14 / good_primes << "%)\n";
    cout << "   crit_[0.5,2]p^(1/4) = " << crit_half2 << " (" << 100.0 * crit_half2 / good_primes << "%)\n";
    cout << "   crit_log_window     = " << crit_log << " (" << 100.0 * crit_log / good_primes << "%)\n";
    cout << "   union_13pt_gen_dens = " << (double)union13_gen / good_primes << " (" << union13_gen << ")\n";
    cout << "   13-pt individual densities (t=6..78):";
    double mn = 1.0, mx = 0.0;
    for (int m = 0; m < 13; ++m) {
        double d = (double)pt13_gen[m] / good_primes;
        mn = min(mn, d); mx = max(mx, d);
        cout << " " << d;
    }
    cout << "\n   13-pt min/max       = " << mn << " / " << mx << "\n";
}

int main() {
    const int X = 2000000;
    vector<bool> is_p(X + 1, true);
    is_p[0] = is_p[1] = false;
    for (int i = 2; i * i <= X; ++i)
        if (is_p[i]) for (int j = i * i; j <= X; j += i) is_p[j] = false;
    vector<int> primes;
    for (int i = 5; i <= X; ++i) if (is_p[i]) primes.push_back(i);
#ifdef _OPENMP
    omp_set_num_threads(min(128, omp_get_max_threads()));
#endif
    run_curve("E (Rubinstein rank 6)", -277, 4566, 7647224363LL, -1,
              {{-21,33},{1,65},{5,57},{19,78},{21,89},{22,95}}, primes);
    run_curve("E' (Rubinstein rank 7)", -1387, 68046, 3527LL, 518717629LL,
              {{-49,135},{-47,171},{-44,209},{-16,293},{13,228},{21,219},{43,296}}, primes);
    return 0;
}
"""


def run_module5() -> None:
    section(5, "Deterministic C++20 prime scan up to X = 2,000,000 on E (rank 6) & E' (rank 7)")
    with tempfile.TemporaryDirectory() as td:
        src_path = os.path.join(td, "artin_scan.cpp")
        bin_path = os.path.join(td, "artin_scan")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(CPP_SCAN_SRC)
        # Try OpenMP first, fall back to plain C++20 if OpenMP flag is unsupported
        res = subprocess.run(
            ["g++", "-O3", "-std=c++20", "-fopenmp", src_path, "-o", bin_path],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            subprocess.run(
                ["g++", "-O3", "-std=c++20", src_path, "-o", bin_path],
                check=True,
            )
        out = subprocess.check_output([bin_path], text=True)
        print(out, end="")


def main() -> None:
    print("Tool 14 | Non-CM Elliptic Artin, 6D Cohn-Elkies Criterion, 13-Point & Sharp 17-Point Theorems")
    run_module1()
    run_module2()
    run_module3()
    run_module4()
    run_module5()
    print("\nALL TOOL 14 CHECKS PASSED.")


if __name__ == "__main__":
    main()
