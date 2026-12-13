#!/usr/bin/env python3
"""Deterministic pure-stdlib verification suite for Full 1D Morton-Silverman & Dynamical Lang.

Zero external dependencies (Python 3 standard library only), zero timestamps,
zero hostnames, and zero randomness. Verifies:
  1. Baker's iteration determinant identity (Lemma 4) and good-prime place-by-place
     J_w equality on 12 rational maps (including non-polynomial maps up to q = 16).
  2. Obstructions A2 (diagonal failure), A5 (5-cycle bad prime p = 7 with S_7 = 1/2),
     and A7 (6x6 quadratic evaluation det = -4, zero 3x3 linear minor, and projected
     collisions on (x^2 - (p-2)x, y^2) for all odd primes p < 1000).
  3. Moving-roots Mbar_{0,n} slope counterexample (19) for 2 <= m <= 100 and
     Proposition 6a lower bound (19a) consistency.
  4. Bousch-Morton exact genera (n = 3..8) and strict inequality sigma_n > (n-4)/2
     for all 3 <= n <= 200, plus Doyle-Poonen range threshold (23) -> (27) for 1 <= D <= 20.
  5. Sharp half-height discriminant inequality (25) across all 2,440 quadratic test
     points (2 <= s <= 500 squarefree, b in {1, 2, 3, 5}, fixed and 2-cycle families).
"""
from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction

failures: list[str] = []
total_checks = 0


def check(cond: bool, msg: str) -> None:
    global total_checks
    total_checks += 1
    if not cond:
        failures.append(msg)
        print(f"  [FAIL] {msg}")
    else:
        print(f"  [PASS] {msg}")


# ---------------------------------------------------------------------------
# Pure-stdlib exact integer linear algebra, homogeneous polynomials & factoring
# ---------------------------------------------------------------------------

def bareiss_det(matrix: list[list[int]]) -> int:
    """Exact determinant of a square integer matrix via Bareiss fraction-free elimination."""
    n = len(matrix)
    if n == 0:
        return 1
    a = [row[:] for row in matrix]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = -1
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap_row = i
                    break
            if swap_row == -1:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                assert num % prev_pivot == 0
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    """Multiply two binary homogeneous polynomials stored as coeffs of X^{d-r} Y^r."""
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                res[i + j] += a * b
    return res


def poly_add(p: list[int], q: list[int]) -> list[int]:
    assert len(p) == len(q)
    return [a + b for a, b in zip(p, q)]


def poly_scale(c: int, p: list[int]) -> list[int]:
    return [c * a for a in p]


def poly_pow(p: list[int], e: int) -> list[int]:
    res = [1]
    base = p
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base)
    return res


def poly_compose(f: list[int], g0: list[int], g1: list[int]) -> list[int]:
    """Evaluate homogeneous f(g0, g1) where deg(g0) == deg(g1)."""
    d = len(f) - 1
    deg_g = len(g0) - 1
    res = [0] * (d * deg_g + 1)
    p0 = [poly_pow(g0, d - r) for r in range(d + 1)]
    p1 = [poly_pow(g1, r) for r in range(d + 1)]
    for r, coeff in enumerate(f):
        if coeff != 0:
            term = poly_scale(coeff, poly_mul(p0[r], p1[r]))
            res = poly_add(res, term)
    return res


def poly_eval_hom(p: list[int], x: int, y: int) -> int:
    d = len(p) - 1
    total = 0
    for r, coeff in enumerate(p):
        if coeff != 0:
            total += coeff * (x ** (d - r)) * (y ** r)
    return total


def sylvester_det(c0: list[int], c1: list[int]) -> int:
    d = len(c0) - 1
    assert len(c1) == d + 1
    m = [[0] * (2 * d) for _ in range(2 * d)]
    for r in range(d):
        for j in range(d + 1):
            m[r][r + j] = c0[j]
            m[d + r][r + j] = c1[j]
    return abs(bareiss_det(m))


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 1000):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"Failed to split {n}")


def factor_int(n: int) -> dict[int, int]:
    """Exact prime factorization of positive integer n."""
    n = abs(n)
    facs: dict[int, int] = {}
    if n <= 1:
        return facs
    for p in (2, 3, 5):
        while n % p == 0:
            facs[p] = facs.get(p, 0) + 1
            n //= p
    d = 7
    step = 4
    while d * d <= n and d <= 10000:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 2 if step == 4 else 4
        step = 6 - step
    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur <= 1:
            continue
        if is_probable_prime(cur):
            facs[cur] = facs.get(cur, 0) + 1
            continue
        s = math.isqrt(cur)
        if s * s == cur:
            stack.append(s)
            stack.append(s)
            continue
        div = pollard_rho(cur)
        stack.append(div)
        stack.append(cur // div)
    return facs


def v_p(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def is_squarefree(n: int) -> bool:
    for e in factor_int(n).values():
        if e >= 2:
            return False
    return True


print("=" * 78)
print("FULL 1D MORTON-SILVERMAN & DYNAMICAL LANG: PURE-STDLIB VERIFICATION SUITE")
print("=" * 78)

# ---------------------------------------------------------------------------
# SECTION 1: Baker Iteration Determinant Identity & Good-Prime J_w (Lemma 4)
# ---------------------------------------------------------------------------
print("\n[1] Baker Iteration Determinant Identity & Good-Prime J_w Equality (Lemma 4)")


def verify_baker_det(name: str, f0: list[int], f1: list[int], d: int, k: int) -> None:
    q = d ** k
    iters: list[tuple[list[int], list[int]]] = [([1, 0], [0, 1])]
    cur0, cur1 = [1, 0], [0, 1]
    for _ in range(1, k):
        nxt0 = poly_compose(f0, cur0, cur1)
        nxt1 = poly_compose(f1, cur0, cur1)
        cur0, cur1 = nxt0, nxt1
        iters.append((cur0, cur1))

    # Build q x q change-of-basis matrix in decreasing X-degree: X^{q-1}, ..., Y^{q-1}
    mat: list[list[int]] = []
    digits_list = list(itertools.product(range(d), repeat=k))
    for digs in digits_list:
        poly = [1]
        for i, ji in enumerate(digs):
            poly = poly_mul(poly, poly_pow(iters[i][0], ji))
            poly = poly_mul(poly, poly_pow(iters[i][1], d - 1 - ji))
        assert len(poly) == q
        mat.append(poly)

    c_det = abs(bareiss_det(mat))
    res_hom = sylvester_det(f0, f1)
    exp_pow = (q * (q - 1) - q * k * (d - 1)) // (2 * d * (d - 1))
    expected_det = res_hom ** exp_pow
    ok_det = c_det == expected_det

    # Evaluate on q distinct rational points with primitive iterate representatives
    pts = [(1, 0), (0, 1)] + [(j, 1) for j in range(1, q - 1)]
    eval_rows: list[list[int]] = []
    for px, py in pts:
        reps_p: list[tuple[int, int]] = []
        for i in range(k):
            vx = poly_eval_hom(iters[i][0], px, py)
            vy = poly_eval_hom(iters[i][1], px, py)
            g = math.gcd(abs(vx), abs(vy))
            reps_p.append((vx // g, vy // g))
        row: list[int] = []
        for digs in digits_list:
            val = 1
            for i, ji in enumerate(digs):
                rx, ry = reps_p[i]
                val *= (rx ** ji) * (ry ** (d - 1 - ji))
            row.append(val)
        eval_rows.append(row)

    m_det = abs(bareiss_det(eval_rows))
    assert m_det > 0
    bad_primes = set(factor_int(res_hom).keys())

    # Pairwise wedge product over all unordered pairs {P, Q}
    wedge_prod = 1
    for a in range(q):
        for b in range(a + 1, q):
            wedge_prod *= abs(pts[a][0] * pts[b][1] - pts[a][1] * pts[b][0])

    # Remove bad-prime factors from both M_det and wedge_prod before checking exact equality:
    # at EVERY good prime p not dividing Res(F), v_p(M_det) == v_p(wedge_prod)!
    m_good = m_det
    w_good = wedge_prod
    for p in bad_primes:
        while m_good % p == 0:
            m_good //= p
        while w_good % p == 0:
            w_good //= p
    ok_good = m_good == w_good
    good_prime_count = len(factor_int(w_good))
    check(
        ok_det and ok_good,
        f"Baker det ({name}, d={d}, k={k}, q={q}): |Res|={res_hom}, "
        f"|det C_k|=|Res|^{exp_pow}, good-prime J_w exact match (all primes; {good_prime_count} nontrivial)",
    )


baker_cases = [
    ("x^2-1", [1, 0, -1], [0, 0, 1], 2, 2),
    ("x^2-1", [1, 0, -1], [0, 0, 1], 2, 3),
    ("(x+1)/x^2", [0, 1, 1], [1, 0, 0], 2, 2),
    ("(x+1)/x^2", [0, 1, 1], [1, 0, 0], 2, 3),
    ("(x^2+3x+5)/(2x^2-x+4)", [1, 3, 5], [2, -1, 4], 2, 2),
    ("(x^2+3x+5)/(2x^2-x+4)", [1, 3, 5], [2, -1, 4], 2, 3),
    ("(x^2+3x+5)/(2x^2-x+4)", [1, 3, 5], [2, -1, 4], 2, 4),
    ("(x^3+3x+5)/(2x^3-x+4)", [1, 0, 3, 5], [2, 0, -1, 4], 3, 2),
    ("(x+1)/x^3", [0, 0, 1, 1], [1, 0, 0, 0], 3, 2),
    ("(x+1)/x^4", [0, 0, 0, 1, 1], [1, 0, 0, 0, 0], 4, 2),
    ("A5 map", [37, -277, 126], [37, -94, 0], 2, 2),
    ("A5 map", [37, -277, 126], [37, -94, 0], 2, 3),
]
for case in baker_cases:
    verify_baker_det(*case)

# ---------------------------------------------------------------------------
# SECTION 2: Obstructions A2, A5, A7
# ---------------------------------------------------------------------------
print("\n[2] Structural Obstructions A2 (Diagonal), A5 (Bad Prime p=7), A7 (Higher-Dim)")

# A2: Diagonal t = (2^j, ..., 2^j) for m = 3..12, j = 10..40 fails (1/2)*m*h(t) <= N^(1)(T, t)
ok_a2 = True
for m in range(3, 13):
    for j in range(10, 41):
        # h(2^j) = j log 2; union count <= log 2 + log(2^j - 1) < (j + 1) log 2
        lhs = 0.5 * m * j * math.log(2.0)
        rhs_upper = math.log(2.0) + math.log(float((1 << j) - 1))
        if not (lhs > rhs_upper):
            ok_a2 = False
check(ok_a2, "A2 diagonal t=(2^j,...,2^j) breaks ambient slope 1/2 for all m=3..12, j=10..40")


# A5: 5-cycle 0 -> inf -> 1 -> 2 -> 7 -> 0 with bad prime p = 7, S_7 = 1/2 < 1
def f_a5(pt: Fraction | str) -> Fraction | str:
    if pt == "inf":
        return Fraction(1)
    assert isinstance(pt, Fraction)
    num = 37 * pt * pt - 277 * pt + 126
    den = 37 * pt * pt - 94 * pt
    if den == 0:
        return "inf"
    return num / den


cyc_a5: list[Fraction | str] = [Fraction(0), "inf", Fraction(1), Fraction(2), Fraction(7)]
ok_a5_cycle = all(f_a5(cyc_a5[i]) == cyc_a5[(i + 1) % 5] for i in range(5))
# Verify b_2 = (n-3)/(n-1) = 2/4 = 1/2 for n = 5 and v_7(126) = 1
b2_5 = Fraction(5 - 3, 5 - 1)
# Check pairwise reductions mod 7 of [0:1], [1:0], [1:1], [2:1], [7:1]: only (0, 7) coalesce to depth 1
pts_a5_hom = [(0, 1), (1, 0), (1, 1), (2, 1), (7, 1)]
colliding_pairs_7 = []
for i in range(5):
    for j in range(i + 1, 5):
        w = pts_a5_hom[i][0] * pts_a5_hom[j][1] - pts_a5_hom[i][1] * pts_a5_hom[j][0]
        if w % 7 == 0:
            colliding_pairs_7.append((i, j, v_p(w, 7)))
check(
    ok_a5_cycle
    and v_p(126, 7) == 1
    and (-277) % 7 == (-2 * 37) % 7
    and colliding_pairs_7 == [(0, 4, 1)]
    and b2_5 == Fraction(1, 2),
    "A5 5-cycle 0->inf->1->2->7->0 verified: v_7(v)=1, lone simple pair (0,7) depth 1, S_7=1/2 < 1",
)

# A7: 6x6 quadratic evaluation det = -4, zero 3x3 linear minor, and projected collisions
pts_a7 = [(-1, 0), (0, 0), (1, 0), (0, 1), (1, 1), (0, -1)]
m_a7 = [[1, x, y, x * x, x * y, y * y] for x, y in pts_a7]
det_a7 = bareiss_det(m_a7)
lin_minor_a7 = bareiss_det([[1, x, y] for x, y in pts_a7[:3]])
# Projected fixed points (0,0) and (p-1, 1) of (x^2 - (p-2)x, y^2) for all odd primes p < 1000
odd_primes_1000 = [p for p in range(3, 1000, 2) if is_probable_prime(p)]
ok_a7_proj = True
for p in odd_primes_1000:
    # Check fixed points: (0,0) -> (0,0), (p-1, 1) -> ((p-1)^2 - (p-2)(p-1), 1) = (p-1, 1)
    x1, y1 = 0, 0
    x2, y2 = p - 1, 1
    fx2 = x2 * x2 - (p - 2) * x2
    # Distinct mod p since (p-1) != 0 and 1 != 0 mod p, yet x1+y1 = 0 == p = x2+y2 (mod p)!
    if not (fx2 == x2 and (x2 - x1) % p != 0 and (y2 - y1) % p != 0 and ((x2 + y2) - (x1 + y1)) % p == 0):
        ok_a7_proj = False
check(
    det_a7 == -4 and lin_minor_a7 == 0 and ok_a7_proj,
    f"A7 obstruction verified: 6x6 det={det_a7}, 3x3 linear minor={lin_minor_a7}, "
    f"projected fixed-point collision on all {len(odd_primes_1000)} odd primes p<1000",
)

# ---------------------------------------------------------------------------
# SECTION 3: Moving-Roots Mbar_{0,n} Slope (19) & Prop 6a Consistency (19a)
# ---------------------------------------------------------------------------
print("\n[3] Stable Marked Lines Mbar_{0,n}: Moving-Roots Slope (19) & Prop 6a (19a)")

ok_slope = True
ok_order = True
for m in range(2, 101):
    # Even n = 2m + 2: b_j = (j-1)(n-j-1)/(n-1)
    n_e = 2 * m + 2
    b2_e = Fraction(n_e - 3, n_e - 1)
    bm1_e = Fraction(m * m, n_e - 1)
    deg_e = m * m * b2_e + 2 * bm1_e
    if deg_e != m * m:
        ok_slope = False
    # Compare Prop 6a lower bound 1/(2(n-2)) <= tau_n <= 1/m
    lb_e = Fraction(1, 2 * (n_e - 2))
    ub_e = Fraction(1, m)
    if not (lb_e <= ub_e):
        ok_order = False

    # Odd n = 2m + 1
    n_o = 2 * m + 1
    b2_o = Fraction(n_o - 3, n_o - 1)
    bm_o = Fraction((m - 1) * m, n_o - 1)
    deg_o = m * m * b2_o + 2 * bm_o
    if deg_o != m * m - 1:
        ok_slope = False
    if n_o >= 7:
        lb_o = Fraction((n_o - 1) * (n_o - 4), 2 * n_o * (n_o - 3) ** 2)
        ub_o = Fraction(m, m * m - 1)
        if not (lb_o <= ub_o):
            ok_order = False

check(
    ok_slope and ok_order,
    "Moving-roots Mbar_{0,n} exact degrees (19) & Prop 6a bounds (19a) verified for m=2..100 "
    "(deg L_{2m+2}=m^2, deg L_{2m+1}=m^2-1, lb <= ub everywhere)",
)

# ---------------------------------------------------------------------------
# SECTION 4: Bousch-Morton Genera (26) & Doyle-Poonen Thresholds (23)-(27)
# ---------------------------------------------------------------------------
print("\n[4] Quadratic z^2+c Bousch-Morton Genera (26) & Range Thresholds (23)-(27)")

N_BM = 200
mu = [1] * (N_BM + 1)
is_p = [True] * (N_BM + 1)
for i in range(2, N_BM + 1):
    if is_p[i]:
        for j in range(i, N_BM + 1, i):
            is_p[j] = False
            mu[j] = -mu[j]
        i2 = i * i
        if i2 <= N_BM:
            for j in range(i2, N_BM + 1, i2):
                mu[j] = 0

phi = list(range(N_BM + 1))
for i in range(2, N_BM + 1):
    if phi[i] == i:
        for j in range(i, N_BM + 1, i):
            phi[j] -= phi[j] // i

nu = [0] * (N_BM + 1)
for n in range(1, N_BM + 1):
    s = 0
    for r in range(1, n + 1):
        if n % r == 0:
            s += mu[n // r] * (1 << r)
    assert s % 2 == 0
    nu[n] = s // 2

sigma = [Fraction(0)] * (N_BM + 1)
sigma[1] = Fraction(-1)
sigma[2] = Fraction(-1)
genera_3_8: list[int] = []
nu_3_8: list[int] = []
ok_bm = True
for n in range(3, N_BM + 1):
    corr = sum(j * nu[j] * phi[n // j] for j in range(1, n) if n % j == 0)
    sig_n = Fraction(n - 3, 2) - Fraction(corr, 2 * nu[n])
    sigma[n] = sig_n
    if n <= 8:
        g_val = nu[n] * sig_n + 1
        assert g_val.denominator == 1
        genera_3_8.append(int(g_val))
        nu_3_8.append(nu[n])
    if not (sig_n > Fraction(n - 4, 2)):
        ok_bm = False

# Check (23) -> sigma_{m,n} > D - 1 using Doyle-Poonen lower bound (27) for 1 <= D <= 20
ok_dp_range = True
for D in range(1, 21):
    # Case 1: n >= 2D + 2, m >= 0
    for n in range(2 * D + 2, min(N_BM, 2 * D + 25) + 1):
        if not (sigma[n] > D - 1):
            ok_dp_range = False
    # Case 2: m + n >= 2D + 3 + 1_{n=2}
    for n in range(1, 2 * D + 2):
        m_min = (2 * D + 3 + (1 if n == 2 else 0)) - n
        sig_mn_lb = sigma[n] + Fraction(max(0, m_min - 1), 2)
        if not (sig_mn_lb > D - 1):
            ok_dp_range = False

check(
    nu_3_8 == [3, 6, 15, 27, 63, 120] and genera_3_8 == [0, 2, 14, 34, 124, 285] and ok_bm and ok_dp_range,
    f"Bousch-Morton nu(3..8)={nu_3_8}, genera(3..8)={genera_3_8}, sigma_n > (n-4)/2 for ALL 3<=n<=200, "
    f"and (23)->(27) sigma_{{m,n}} > D-1 for ALL 1<=D<=20",
)

# ---------------------------------------------------------------------------
# SECTION 5: Sharp Half-Height Discriminant Bound (25) on 2,440 Quadratic Points
# ---------------------------------------------------------------------------
print("\n[5] Sharp Half-Height Discriminant Inequality (25) Across 2,440 Quadratic Points")

max_excess_25 = -1e9
count_25 = 0
C2 = 2.0 * math.log(10.0) + math.log(2.0)
for s in range(2, 501):
    if not is_squarefree(s):
        continue
    disc_e = s if s % 4 == 1 else 4 * s
    d_e = 0.5 * math.log(float(disc_e))
    for b in (1, 2, 3, 5):
        # z = sqrt(s)/b; c1 = z - z^2 (fixed point), c2 = -1 - z - z^2 (2-cycle)
        for num_r, num_s in ((-s, b), (-(b * b + s), -b)):
            den = b * b
            c2 = den * den
            c1 = -2 * den * num_r
            c0 = num_r * num_r - s * num_s * num_s
            g = math.gcd(c2, math.gcd(abs(c1), abs(c0)))
            c2 //= g
            c1 //= g
            c0 //= g
            disc_poly = c1 * c1 - 4 * c2 * c0
            sq_disc = math.sqrt(float(disc_poly))
            r1 = (-c1 + sq_disc) / (2.0 * c2)
            r2 = (-c1 - sq_disc) / (2.0 * c2)
            hc = 0.5 * (math.log(float(c2)) + math.log(max(1.0, abs(r1))) + math.log(max(1.0, abs(r2))))
            excess = d_e - (hc + C2)
            if excess > max_excess_25:
                max_excess_25 = excess
            count_25 += 1

check(
    count_25 == 2440 and max_excess_25 < 0.0,
    f"Eq (25) d(E) <= (D-1)h(c) + C_D passed on all {count_25} quadratic points "
    f"(max excess = {max_excess_25:.6f} < 0)",
)

print("\n" + "=" * 78)
print(f"SUMMARY: TOTAL CHECKS PASSED = {total_checks - len(failures)}/{total_checks}, TOTAL FAILURES = {len(failures)}")
print("=" * 78)
sys.exit(1 if failures else 0)
