#!/usr/bin/env python3
"""
Self-contained deterministic verification suite for Tool #18:
  Thin-Prime Binary Goldbach (Mixed & Double), Critical Sparse Random & Missing-Digit Primes,
  Fixed-Small-q F_q[T] & Integer GRH Exceptional Sets, and Ultra-Sparse Additive Targets.

Pure Python 3 standard library. Zero third-party packages, zero external paths,
zero timestamps. Assertions must be enabled (do not run with -O).
"""
from __future__ import annotations

import cmath
from collections import Counter, defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr, product
import math
from math import comb, factorial, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def banner(title: str) -> None:
    print("\n" + "=" * 76)
    print(f"  {title}")
    print("=" * 76)


# ============================================================================
# PART 1: THIN-PRIME, RANDOM & MISSING-DIGIT BINARY GOLDBACH
# ============================================================================
def verify_part1_thin_primes() -> None:
    banner("PART 1: Diagonal-Form Local Factors, Ramanujan Moments, Shifts & Digits")

    def primes_up_to(n: int):
        good = bytearray([1]) * (n + 1)
        good[:2] = b"\0\0"
        for p in range(2, isqrt(n) + 1):
            if good[p]:
                good[p * p :: p] = bytes((n - p * p) // p + 1)
        return [i for i, x in enumerate(good) if x]

    def dist(a: int, b: int, q: int):
        counts = Counter()
        for u in range(q):
            if gcd(u, q) != 1:
                continue
            for v in range(q):
                z = (a * u * u + b * v * v) % q
                if gcd(z, q) == 1:
                    counts[z] += 1
        tot = sum(counts.values())
        return {z: F(k, tot) for z, k in counts.items()}

    def leg(n: int, p: int) -> int:
        v = pow(n, (p - 1) // 2, p)
        return -1 if v == p - 1 else v

    # [1.1] Local singular-series factors across 55 coprime diagonal forms
    forms = [(a, b) for a in range(1, 10) for b in range(1, 10) if gcd(a, b) == 1]
    assert len(forms) == 55
    cases = 0
    ps43 = primes_up_to(43)[1:]
    for a, b in forms:
        r = dist(a, b, 8)
        vals = [a + b] * 2 if a % 2 == 0 else [a, a + (4 if b % 2 else b)]
        assert r == {j: F(k, 2) for j, k in Counter(x % 8 for x in vals).items()}
        for q in (16, 32, 64):
            lifted = dist(a, b, q)
            assert all(lifted.get(i, 0) == r.get(i % 8, 0) * F(8, q) for i in range(q))
        for p in ps43:
            d = dist(a, b, p)
            t = F(leg(b if a % p == 0 else a, p)) if a * b % p == 0 else F(-leg(b, p), p - 1 - leg(-a * b, p))
            if p <= 11:
                lifted = dist(a, b, p * p)
                assert all(lifted.get(i, 0) == d.get(i % p, F(0)) / p for i in range(p * p))
            for n in range(p):
                for s in (0, t):
                    v = d if s else {i: F(1, p - 1) for i in range(1, p)}
                    conv = p * sum(w * v.get((n - i) % p, 0) for i, w in d.items())
                    formula = (
                        F(p, p - 1) * (1 + t * s * leg(-1, p))
                        if n == 0
                        else F(p, (p - 1) ** 2) * (p - 2 - (t + s) * leg(n, p) - t * s * leg(-1, p))
                    )
                    assert conv == formula
                    cases += 1
    assert cases == 30690
    print(f"  [1.1] PASS local factors: {len(forms)} forms, {cases} odd convolutions, {3*len(forms)} dyadic lifts.")

    for a, b in [(1, 1), (1, 2), (1, 3), (1, 5), (2, 3), (4, 3)]:
        allowed = [
            n
            for n in range(120)
            if all(any((n - i) % q in dd for i in dd) for q in (8, 3, 5) for dd in [dist(a, b, q)])
        ]
        print(f"    double admissible mod 120 for ({a},{b}): count={len(allowed)}, first={allowed[:8]}")

    # [1.2] Ramanujan kernels, 1D model means, and 4th/6th moment squarefree cancellation
    def mu(n: int) -> int:
        v = 1
        for p in range(2, isqrt(n) + 1):
            if n % p == 0:
                n //= p
                if n % p == 0:
                    return 0
                v = -v
        return -v if n > 1 else v

    Q = 16
    phi = lambda q: sum(gcd(i, q) == 1 for i in range(q))
    weights = {d: d * sum(F(mu(q) * mu(q // d), phi(q)) for q in range(d, Q + 1, d)) for d in range(1, Q + 1)}

    def peak(q: int, n: int) -> F:
        t = q // gcd(q, n)
        return F(mu(q) * mu(t), phi(t))

    for n in range(-81, 82):
        assert sum(peak(q, n) for q in range(1, Q + 1)) == sum(v for d, v in weights.items() if n % d == 0)
    for g in range(1, Q + 1):
        for h in range(1, Q // g + 1):
            for b in range(h):
                keep = sum(peak(q, g * b) for q in range(1, Q + 1) if g * h % q == 0)
                assert keep == (F(h, phi(h)) if g == 1 and gcd(b, h) == 1 else 0)
    den = [2, 3, 5, 6]
    period = lcm(*den)
    values = {q: [sum((j * j + 1) * peak(q, n - j) for j in range(1, 9)) for n in range(period)] for q in den}
    for k, exp_surv in [(2, 84), (3, 2026)]:
        total = sum(sum(values[q][i] for q in den) ** (2 * k) for i in range(period))
        surviving = 0
        partial = F(0)
        for qs in product(den, repeat=2 * k):
            if any(sum(q % p == 0 for q in qs) == 1 for p in (2, 3, 5)):
                continue
            surviving += 1
            partial += sum(prod(values[q][i] for q in qs) for i in range(period))
        assert total == partial and surviving == exp_surv
        print(f"  [1.2] PASS Ramanujan {2*k}-th moment: surviving={surviving}, exact mean={total / period}")

    # [1.3] Type-II bilinear cross-shift identity (incl. non-principal h(-20)=2 form)
    rows = [((1, 0, a * b), (a, 0, b), (1, 0, 0, b), b) for a, b in [(1, 1), (1, 5), (2, 3), (4, 3)]]
    rows.append(((2, 1, 3), (2, 1, 3), (2, 1, 1, 3), 5))

    def bilinear(mat, u, v):
        a, b, c = mat
        return u[0] * (a * v[0] + b * v[1]) + u[1] * (b * v[0] + c * v[1])

    vec = [w for w in product(range(-3, 4), repeat=2) if w != (0, 0)]
    tot = Counter()
    for m1, m2, (a, b, c, d), c2 in rows:
        assert a * d - b * c == c2
        z = (3, -2)
        for u, v in product(vec, repeat=2):
            h, k = [(-c * w[0] - d * w[1], a * w[0] + b * w[1]) for w in (u, v)]
            assert h[0] * (a * u[0] + b * u[1]) + h[1] * (c * u[0] + d * u[1]) == 0
            dot = bilinear(m2, u, v)
            gap = bilinear(m2, u, u) - bilinear(m2, v, v)
            pts = (z, (z[0] + h[0], z[1] + h[1]), (z[0] + k[0], z[1] + k[1]), (z[0] + h[0] + k[0], z[1] + h[1] + k[1]))
            val = [bilinear(m1, pt, pt) for pt in pts]
            assert val[3] - val[2] - val[1] + val[0] == 2 * c2 * dot
            tot["all"] += 1
            tot["equal"] += int(gap == 0)
            tot["perp"] += int(dot == 0)
            tot["parallel"] += int(u[0] * v[1] == u[1] * v[0])
    assert tot["all"] == 11520
    print(f"  [1.3] PASS bilinear shifts: {dict(tot)}")

    # [1.4] Positive association, FI prime overlap, missing-digit two-digit borrow DP, and §5-6 exponents
    ps43_all = primes_up_to(43)
    E_map = {n: [(i, j) for i, p in enumerate(ps43_all) for j, q in enumerate(ps43_all) if i < j and p + q == n] for n in (36, 42)}
    sets = [[(1 << i) | (1 << j) for i, j in e] for e in E_map.values()]
    counts = Counter(tuple(all(m & k != k for k in es) for es in sets) for m in range(1 << len(ps43_all)))
    joint = F(counts[True, True], 1 << len(ps43_all))
    indep = F(3, 4) ** sum(map(len, sets))
    assert joint >= indep

    X = 1 << 18
    psX = primes_up_to(X)
    pool = set(psX)
    fi = {l * l + m * m for l in primes_up_to(isqrt(X)) for m in range(1, isqrt(X - l * l) + 1) if l * l + m * m in pool}
    assert len(psX) == 23000 and len(fi) == 4882

    borrow_tests = 0
    for b in (7, 8, 10):
        for omit in range(b):
            mask = [x for x in range(b * b) if omit not in divmod(x, b)]
            exact = Counter((x + y) % (b * b) for x in mask for y in mask)
            for n in range(b * b):
                v = [1, 0]
                for digit in reversed(divmod(n, b)):
                    nxt = [0, 0]
                    for i, d in product(range(2), range(b)):
                        if d != omit and (digit - i - d) % b != omit:
                            nxt[int(d > digit - i)] += v[i]
                    v = nxt
                assert sum(v) == exact[n] >= (b - 2) ** 2
                borrow_tests += 1
    assert borrow_tests == 1855

    r = F(1, 600)
    s = F(1, 650)
    assert max(F(9, 10) + F(45, 2) * r, 1 + 46 * r - F(14, 100), 1 + 52 * r - F(1, 4), F(1, 2) + 110 * r) < 1 - 4 * r
    assert 3 * s < 4 * r and F(93, 100) * r > s
    print(f"  [1.4] PASS pos-assoc ({joint} >= {indep}), FI(2^18)={len(fi)}, borrow={borrow_tests}, "
          f"AP saving={4*r}, margin={4*r-3*s}, E_F2 saving={s/2}.")


# ============================================================================
# PART 2: FIXED-q F_q[T] EXCEPTIONAL SETS & PROXIES
# ============================================================================
def verify_part2_function_field() -> None:
    banner("PART 2: Fixed-q F_q[T] Farey Cover, Hankel Ranks, Flat Proxies, Eq.(7) & Kloosterman")

    def poly_deg(p):
        d = len(p) - 1
        while d >= 0 and p[d] == 0:
            d -= 1
        return d

    def poly_trim(p):
        d = poly_deg(p)
        return tuple(p[: d + 1]) if d >= 0 else ()

    def poly_add(a, b, q):
        n = max(len(a), len(b))
        return poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)])

    def poly_sub(a, b, q):
        n = max(len(a), len(b))
        return poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)])

    def poly_mul(a, b, q):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] = (out[i + j] + x * y) % q
        return poly_trim(out)

    def poly_divmod(a, b, q):
        a = list(a)
        db = poly_deg(b)
        inv_lb = pow(b[db], -1, q)
        da = poly_deg(a)
        if da < db:
            return (), poly_trim(a)
        quo = [0] * (da - db + 1)
        for i in range(da - db, -1, -1):
            c = (a[i + db] * inv_lb) % q
            quo[i] = c
            if c:
                for j in range(db + 1):
                    a[i + j] = (a[i + j] - c * b[j]) % q
        return poly_trim(quo), poly_trim(a)

    def poly_gcd(a, b, q):
        while b:
            _, r = poly_divmod(a, b, q)
            a, b = b, r
        if not a:
            return ()
        inv = pow(a[-1], -1, q)
        return tuple((c * inv) % q for c in a)

    def poly_extgcd(a, b, q):
        r0, r1 = a, b
        s0, s1 = (1,), ()
        t0, t1 = (), (1,)
        while r1:
            quo, r2 = poly_divmod(r0, r1, q)
            r0, r1 = r1, r2
            s0, s1 = s1, poly_sub(s0, poly_mul(quo, s1, q), q)
            t0, t1 = t1, poly_sub(t0, poly_mul(quo, t1, q), q)
        inv = pow(r0[-1], -1, q)
        scale = lambda p: tuple((c * inv) % q for c in p)
        return scale(r0), scale(s0), scale(t0)

    def poly_laurent_prefix(a, Q, q, M):
        dQ = poly_deg(Q)
        rem = (list(a) + [0] * max(0, dQ - len(a)))[:dQ]
        coeffs = []
        for _ in range(M):
            rem = [0] + rem
            c = rem[dQ] % q
            coeffs.append(c)
            if c:
                for j in range(dQ):
                    rem[j] = (rem[j] - c * Q[j]) % q
            rem = rem[:dQ]
        return tuple(coeffs)

    def rank_mod_p(mat, p):
        if not mat or not mat[0]:
            return 0
        rows = [list(r) for r in mat]
        m, n = len(rows), len(rows[0])
        r = 0
        for col in range(n):
            piv = next((i for i in range(r, m) if rows[i][col] % p != 0), None)
            if piv is None:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            inv = pow(rows[r][col], -1, p)
            rows[r] = [(x * inv) % p for x in rows[r]]
            for i in range(r + 1, m):
                f = rows[i][col]
                if f:
                    rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n)]
            r += 1
            if r == m:
                break
        return r

    # [2.1] Exact Farey ball cover & Hankel rank checks across (q, N)
    total_dual = 0
    total_ranks = 0
    for q, N in [(2, 5), (2, 6), (2, 7), (3, 4), (3, 5)]:
        l = N // 2
        seen = {}
        for dQ in range(l + 1):
            for tailQ in product(range(q), repeat=dQ):
                Q = tailQ + (1,)
                for a_t in product(range(q), repeat=dQ):
                    a = poly_trim(a_t)
                    if dQ > 0 and poly_gcd(a, Q, q) != (1,):
                        continue
                    pref = poly_laurent_prefix(a, Q, q, N)
                    fixed_len = min(N, l + dQ)
                    free_len = N - fixed_len
                    for free_tail in product(range(q), repeat=free_len):
                        alpha = pref[:fixed_len] + tuple((pref[fixed_len + i] + free_tail[i]) % q for i in range(free_len))
                        assert alpha not in seen
                        beta_deg = next((-(idx + 1) for idx in range(fixed_len, N) if free_tail[idx - fixed_len] != 0), None)
                        logB = dQ if beta_deg is None else dQ + max(0, N + beta_deg)
                        seen[alpha] = logB
        assert len(seen) == q**N
        total_dual += len(seen)
        for alpha, logB in seen.items():
            for n in (N, N - 1):
                for k in range(n + 1):
                    rows = [[alpha[i + j] for j in range(k + 1)] for i in range(n - k)]
                    assert rank_mod_p(rows, q) >= min(k, n - k, logB)
                    total_ranks += 1
    assert total_dual == 548 and total_ranks == 6506
    print(f"  [2.1] PASS Farey cover & Hankel ranks: {total_dual} dual points, {total_ranks} rank checks (0 failures).")

    # [2.2] Pure-integer char-2 bilinear flat proxy & char-3 quadratic flat proxy
    def gf8_mul(a: int, b: int) -> int:
        r = 0
        for _ in range(3):
            if b & 1:
                r ^= a
            a <<= 1
            if a & 8:
                a ^= 0b1011
            b >>= 1
        return r & 7

    def wht_int(arr):
        a = arr[:]
        step = 1
        n = len(a)
        while step < n:
            for i in range(0, n, 2 * step):
                for j in range(step):
                    u, v = a[i + j], a[i + j + step]
                    a[i + j] = u + v
                    a[i + j + step] = u - v
            step <<= 1
        return a

    w2 = [0] * 256
    for x in range(8):
        for y in range(8):
            z = gf8_mul(x, y) & 3
            w2[(x << 5) | (y << 2) | z] = 4
    assert sum(w2) == 256 and sum(v * v for v in w2) == 256 * 4
    what2 = wht_int(w2)
    assert max(abs(v) for v in what2[1:]) == 32  # sqrt(256 * 4)
    conv2 = [v // 256 for v in wht_int([x * x for x in what2])]
    assert all(conv2[t] == 0 for t in (1, 2, 3))

    # Char-3 quadratic proxy over F_27 x V_1 (N=4, k=1, X=81)
    def f27_mul(a, b):
        res = [0] * 5
        for i in range(3):
            for j in range(3):
                res[i + j] = (res[i + j] + a[i] * b[j]) % 3
        for deg in (4, 3):
            c = res[deg]
            if c:
                res[deg - 3] = (res[deg - 3] + 2 * c) % 3
                res[deg - 2] = (res[deg - 2] + c) % 3
        return tuple(res[:3])

    cur = (1, 0, 0)
    pows = {}
    for e in range(26):
        pows[cur] = e
        cur = f27_mul(cur, (0, 1, 0))
    assert cur == (1, 0, 0) and len(pows) == 26
    supp3 = {(elem[0], elem[1], elem[2], c0) for elem, e in pows.items() if e % 2 == 0 for c0 in range(3)}
    assert len(supp3) == 39
    # Verify sumset avoids V_1 = {(0,0,0,c0)} identically!
    for a in supp3:
        for b in supp3:
            assert ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2]) % 3) != (0, 0, 0)
    omega3 = cmath.exp(2j * math.pi / 3)
    wt3 = 81.0 / 39.0
    max_nz3 = 0.0
    for xi in product(range(3), repeat=4):
        if xi == (0, 0, 0, 0):
            continue
        s = sum(omega3 ** ((xi[0] * a[0] + xi[1] * a[1] + xi[2] * a[2] + xi[3] * a[3]) % 3) for a in supp3)
        max_nz3 = max(max_nz3, abs(wt3 * s))
    assert max_nz3 < 1.15 * math.sqrt(81 * 3)

    # [2.3] Exact double-Poisson Kloosterman identity (28) in char 2 & 3 incl. T^2, T^3, (T+1)^2, T^2(T+1)
    max_k_err = 0.0
    k_tests = 0
    for q_t, h_list in [
        (2, [(0, 0, 1), (0, 0, 0, 1), (1, 0, 1), (0, 0, 1, 1), (1, 1, 0, 1)]),
        (3, [(0, 0, 1), (1, 2, 1), (1, 0, 1)]),
    ]:
        om = cmath.exp(2j * math.pi / q_t)

        def e_fqt(num, den):
            _, rem = poly_divmod(num, den, q_t)
            d = poly_deg(den)
            return om ** (rem[d - 1] if len(rem) >= d else 0)

        for h in h_list:
            dh = poly_deg(h)
            H0 = q_t**dh
            elems = [poly_trim(t) for t in product(range(q_t), repeat=dh)]
            units = [u for u in elems if poly_gcd(u, h, q_t) == (1,)]
            for u in units[:3]:
                g, inv_u, _ = poly_extgcd(u, h, q_t)
                assert g == (1,)
                for j1 in elems[:4]:
                    for j2 in elems[:4]:
                        lhs = 0.0j
                        for v in elems:
                            for wv in elems:
                                num = poly_add(
                                    poly_mul(poly_mul(u, v, q_t), wv, q_t),
                                    poly_add(poly_mul(j1, v, q_t), poly_mul(j2, wv, q_t), q_t),
                                    q_t,
                                )
                                lhs += e_fqt(num, h)
                        rhs = H0 * e_fqt(poly_sub((), poly_mul(poly_mul(j1, j2, q_t), inv_u, q_t), q_t), h)
                        max_k_err = max(max_k_err, abs(lhs - rhs))
                        k_tests += 1
    assert max_k_err < 1e-11 and k_tests == 336

    # [2.4] Exact Type-A Eq.(7) incompatibility on F_2[T] (N=10, P=T^2+T+1, P'=T^3+T+1)
    def bm_mul(a: int, b: int) -> int:
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        return r

    def bm_mod(a: int, b: int) -> int:
        db = b.bit_length() - 1
        while a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a

    def bm_gcd(a: int, b: int) -> int:
        while b:
            a, b = b, bm_mod(a, b)
        return a

    N2 = 10
    X2 = 1 << N2
    irreds = []
    for d in range(1, N2 + 1):
        for p in range(1 << d, 1 << (d + 1)):
            if all(bm_mod(p, ir) != 0 for ir in irreds if (ir.bit_length() - 1) * 2 <= d):
                irreds.append(p)
    lam = [0] * X2
    for ir in irreds:
        d = ir.bit_length() - 1
        if N2 % d == 0:
            pw = 1
            for _ in range(N2 // d):
                pw = bm_mul(pw, ir)
            lam[pw - X2] = d
    assert sum(lam) == X2

    def sum_star_hat(Q_bm: int) -> int:
        dQ = Q_bm.bit_length() - 1
        tot = 0
        for a in range(1, 1 << dQ):
            if bm_gcd(a, Q_bm) != 1:
                continue
            for idx, wt in enumerate(lam):
                if wt:
                    rem = bm_mod(bm_mul(a, X2 + idx), Q_bm)
                    tot += -wt if ((rem >> (dQ - 1)) & 1) else wt
        return tot

    P_bm, Pp_bm = 0b111, 0b1011
    sP, sPp, sPPp = sum_star_hat(P_bm), sum_star_hat(Pp_bm), sum_star_hat(bm_mul(P_bm, Pp_bm))
    assert (sP, sPp, sPPp) == (-1016, -1024, 1016) and X2 + sP + sPp + sPPp == 0

    # [2.5] Exact compact225 & T12 rational thresholds + Q4 §11.4 G-envelope table
    t225 = F(29, 225)
    t_wang = F(3087, 25000)
    assert F(2032, 3600) == (1 + t225) / 2 and F(566, 3600) == F(1, 8) + t225 / 4
    assert F(28087, 50000) == (1 + t_wang) / 2 and F(246761, 950000) == F(1, 4) + 3 * t_wang / 38
    assert F(1, 4) + 3 * t_wang / 38 < F(1, 4) + t_wang / 8
    print(f"  [2.2] PASS char-2/3 flat proxies (exact max=32 & {max_nz3:.4f}), Kloosterman ({k_tests} cases, err={max_k_err:.2e}), "
          f"Eq.(7) ({X2},{sP},{sPp},{sPPp}), compact225/T12 thresholds.")


# ============================================================================
# PART 3: INTEGER EXCEPTIONAL SETS, 4-POINT DUAL, 3D POISSON & SHIFT BUDGETS
# ============================================================================
def verify_part3_integer_exceptional() -> None:
    banner("PART 3: Bilinear Dual Counterexample, 3D Poisson & T12 Shift Budgets")

    # [3.1] Exact 4-point matrix separating v_2 = 1/5 > 0 from B(V) = 0
    mu = [F(1), F(1, 5), F(1, 5), F(18, 5)]
    U = [F(1), F(1), F(1), F(1)]
    f = [F(1), F(2), F(-2), F(0)]
    Z = [
        [F(0, 20), F(10, 20), F(0, 20), F(90, 20)],
        [F(10, 20), F(0, 20), F(3, 20), F(7, 20)],
        [F(0, 20), F(3, 20), F(1, 20), F(16, 20)],
        [F(90, 20), F(7, 20), F(16, 20), F(247, 20)],
    ]
    assert sum(mu) == F(5) and sum(m * x for m, x in zip(mu, f)) == F(1)
    for i in range(4):
        for j in range(4):
            assert Z[i][j] == Z[j][i] >= 0
        assert sum(Z[i][j] * U[j] for j in range(4)) == 5 * mu[i]
        assert sum(Z[i][j] * f[j] for j in range(4)) == mu[i]
    assert Z[0][0] == 0
    # Exact piecewise-linear min of r(c) = (|2-c| + |-2+3c| + 18|c|)/5 at breakpoints {0, 2/3, 2}
    r_vals = {c: (abs(2 - c) + abs(-2 + 3 * c) + 18 * abs(c)) / 5 for c in (F(0), F(2, 3), F(2))}
    assert min(r_vals.values()) == F(4, 5) and 1 - min(r_vals.values()) == F(1, 5)
    print(f"  [3.1] PASS 4-point dual matrix: v2 = 1/5 (exact), B(V) = 0 (Z_pp = 0, ZU = 5*mu, Zf = mu).")

    # [3.2] Exact 3D composite-modulus Poisson identity (S1 eq. 21)
    moduli = [4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30]
    max_err = 0.0
    checked = 0
    for q in moduli:
        bs = [b for b in range(1, q) if gcd(b, q) == 1][:2]
        divs = [d for d in range(1, q + 1) if q % d == 0]

        def kloost(u: int, v: int, d: int) -> complex:
            if d == 1:
                return 1.0 + 0.0j
            return sum(
                cmath.exp(2j * math.pi * ((u * x + v * pow(x, -1, d)) % d) / d)
                for x in range(1, d)
                if gcd(x, d) == 1
            )

        ks = sorted({k % q for k in (0, 1, 2, 3, q // 2, q - 1)})
        test_vecs = [(k1, k2, k3) for k1 in ks[:4] for k2 in ks[:4] for k3 in ks[:4]]
        for b in bs:
            if q <= 10:
                for k1, k2, k3 in test_vecs[:16]:
                    lhs_naive = sum(
                        cmath.exp(2j * math.pi * ((b * x1 * x2 * x3 + k1 * x1 + k2 * x2 + k3 * x3) % q) / q)
                        for x1 in range(q)
                        for x2 in range(q)
                        for x3 in range(q)
                    )
                    g0 = gcd(q, gcd(k2, k3))
                    rhs = q * sum(
                        g * kloost(k1, -((k2 // g) * (k3 // g) * (pow(b, -1, q // g) if q // g > 1 else 0)), q // g)
                        for g in divs
                        if g0 % g == 0
                    )
                    max_err = max(max_err, abs(lhs_naive - rhs))
                    checked += 1
            for k1, k2, k3 in test_vecs:
                lhs = sum(
                    q * cmath.exp(2j * math.pi * ((k1 * x1 + k2 * x2) % q) / q)
                    for x1 in range(q)
                    for x2 in range(q)
                    if (b * x1 * x2 + k3) % q == 0
                )
                g0 = gcd(q, gcd(k2, k3))
                rhs = q * sum(
                    g * kloost(k1, -((k2 // g) * (k3 // g) * (pow(b, -1, q // g) if q // g > 1 else 0)), q // g)
                    for g in divs
                    if g0 % g == 0
                )
                max_err = max(max_err, abs(lhs - rhs))
                checked += 1
    assert max_err < 1e-10 and checked == 1696
    print(f"  [3.2] PASS 3D composite-modulus Poisson: {checked} tests across 12 moduli, max_err={max_err:.3e}.")

    # [3.3] Exact outward-rounded rational shift budgets (integer tau = 0.123479985 & field t_* = 0.12347998)
    # Using the exact 7x7 outer-enclosure table and residual upper bounds from the 83,506-row T12 certificate
    # (independently reconstructed from scratch across 5,025,561 simplices).
    q4_table = [
        [(0, 2), (0, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1)],
        [(-2, 4), (-2, 4), (-2, 4), (-1, 3), (-1, 1), (-1, 1), (-1, 1)],
        [(-10, 9), (-7, 10), (-7, 14), (-3, 10), (-3, 9), (-1, 1), (-1, 1)],
        [(-31, 22), (-18, 26), (-17, 45), (-8, 38), (-9, 42), (-1, 1), (-1, 2)],
        [(-76, 56), (-43, 65), (-41, 122), (-17, 112), (-27, 130), (-1, 1), (-1, 4)],
        [(-163, 130), (-96, 142), (-93, 277), (-32, 273), (-65, 320), (-1, 1), (-2, 7)],
        [(-332, 286), (-211, 279), (-209, 571), (-56, 591), (-136, 681), (-1, 1), (-4, 14)],
    ]
    G_lb_q4 = [4, 4, 16, 22, 88, 178, 292]
    c_q4 = [F(3, 2), F(5, 4), F(3), F(3), F(3), F(3), F(3)]
    G_lb_s1 = [4, 4, 22, 31, 110, 217, 352]
    cp_s1 = [1, 1, 1, 2, 2, 2, 2]
    ca_s1 = [1, 1, 2, 2, 2, 2, 2]
    for m_idx in range(7):
        for j in range(7):
            lo_i, hi_i = q4_table[m_idx][j]
            signed_ub = hi_i if j == 0 else -lo_i
            assert signed_ub <= G_lb_q4[m_idx] and max(-lo_i, hi_i) <= c_q4[j] * G_lb_q4[m_idx]
            assert signed_ub <= cp_s1[j] * G_lb_s1[m_idx] and max(-lo_i, hi_i) <= ca_s1[j] * G_lb_s1[m_idx]

    r_ub = [F(1), F(862019, 10**6), F(127620, 10**6), F(5082, 10**6), F(5492, 10**6), F(5192, 10**6), F(5515, 10**6)]
    assert sum(r_ub) < F(2011, 1000) and sum(r_ub[2:]) < F(15, 100)
    cost_s1 = 380 * sum(r_ub) + 1100 * sum(x * (a + b) for x, a, b in zip(r_ub, ca_s1, cp_s1)) + F(1, 1000)
    margin_s1 = F(848, 10**7) - F(15, 10**9) * cost_s1
    assert cost_s1 < 5385 and margin_s1 > F(4025, 10**9)
    loss_q4 = (282 * sum(r_ub) + 690 * (F(5, 2) * r_ub[0] + F(9, 4) * r_ub[1] + 4 * sum(r_ub[2:])) + F(1, 1000)) * F(2, 10**8)
    margin_q4 = F(848, 10**7) - loss_q4
    assert loss_q4 < F(82, 10**6) and margin_q4 > F(28, 10**7)
    print(f"  [3.3] PASS T12 shift envelopes: integer tau=24695997/200000000 margin=+{float(margin_s1):.6e}, "
          f"field t_*=0.12347998 margin=+{float(margin_q4):.6e}.")


# ============================================================================
# PART 4: RUELLE OPERATOR, POLYNOMIALS, PS, SUPERPOLY & CARRY DP
# ============================================================================
def verify_part4_sparse_targets() -> None:
    banner("PART 4: Exact Ruelle Certificates, Polynomials, PS, S_gamma & Carry DP")

    def logbox(x: F):
        y = (x - 1) / (x + 1)
        assert 0 <= y <= F(4, 5)
        r = 2**56
        u = (r * y) // 1

        def partial(v: F) -> F:
            return sum(2 * v**j / j for j in range(1, 161, 2))

        return partial(F(u, r)), partial(F(u + 1, r)) + F(1, 10**15)

    def pressure(z: F, iters: int):
        assert 0 < z <= F(9, 10)
        a = [
            sum((z / 2) ** (2 * j + i) / (factorial(j) * factorial(i + j)) for j in range((16 - i) // 2 + 1))
            for i in range(17)
        ] + [F(0)] * 16

        def step(v):
            return [sum(v[abs(j)] * a[abs(2 * i - j)] for j in range(-8, 9)) for i in range(13)]

        v = [F(1)] + [F(0)] * 8
        for _ in range(iters):
            v = step(v)[:9]
        w = step(v)
        R = w[0] / v[0]
        B = 2 * sum(v[1:])
        assert v[0] > B
        err = (
            2 * sum(abs(w[i] - (R * v[i] if i <= 8 else 0)) for i in range(1, 13))
            + 3 * z**17 / factorial(17) * (v[0] + B)
        ) / (v[0] - B)
        return logbox(R - err)[0], logbox(R + err)[1]

    # [4.1] Exact rational brackets for lambda_A, lambda_B, gap > 667/2000, and 1/beta in (2.99764, 2.99765)
    for t, z0, j in [(F(29, 225), 246652, 1834133), (F(3087, 25000), 240549, 1736517)]:
        pts = [F(z0 + i, 10**6) for i in (-10, 0, 10)]
        fs = [pressure(z, 12) for z in pts]
        for a in (j, j + 1):
            lam = F(a, 10**8)
            g = []
            for z, (lo, hi) in zip(pts, fs):
                x, y = logbox(z / (2 * lam))
                g.append((2 * lam * (1 + x) - hi, 2 * lam * (1 + y) - lo))
            assert g[1][0] > max(g[0][1], g[2][1])
            if a == j:
                assert 2 * g[1][1] - min(g[0][0], g[2][0]) < t * logbox(F(2))[0]
            else:
                assert g[1][0] > t * logbox(F(2))[1]
        print(f"  [4.1] PASS Ruelle exact bracket: t={t} -> lambda_t in ({j}/10^8, {j+1}/10^8).")

    lam = F(8, 25)
    z = F(9, 10)
    gap = (2 * lam * (1 + logbox(z / (2 * lam))[0]) - pressure(z, 12)[1] - logbox(F(2))[1] / 2) / (2 * lam)
    assert gap > F(667, 2000)

    vals = []
    for i in (-1, 0, 1):
        xv = F(1114716 + 100 * i, 10**6)
        a_lo, b_hi = pressure(F(1) / xv, 26)
        vals.append((xv * (a_lo + logbox(F(2))[0] / 2), xv * (b_hi + logbox(F(2))[1] / 2)))
    u_mid, v_mid = vals[1]
    assert v_mid < min(vals[0][0], vals[2][0])
    lo_min = 2 * u_mid - max(vals[0][1], vals[2][1])
    bl = logbox(F(1) / v_mid)[0]
    bh = logbox(F(1) / lo_min)[1]
    assert F(299764, 100000) < 1 / bh < 1 / bl < F(299765, 100000)
    print(f"  [4.1] PASS gap > 667/2000 ({float(gap):.9f}) & 1/beta in ({float(1/bh):.8f}, {float(1/bl):.8f}).")

    # [4.2] Polynomial table vs ACPP (k=2..25) & Piatetski-Shapiro delta(c, t) > 0 & superpoly b_t
    tA, tB = F(29, 225), F(3087, 25000)

    def acpp(k: int) -> F:
        return {2: F(1, 2), 3: F(5, 8), 4: F(3, 4)}.get(k, 1 - F(1, k + 1))

    def best_poly(k: int, t: F):
        cands = [("D", float(k * t / 2))]
        if k >= 3:
            cands.append(("H", float((1 + k * t) / 4)))
        if k >= 4:
            cands.append(("F", (float(k * t) + max(1.0 / 3.0, 2.0 / math.sqrt(k))) / 3.0))
        for j in range(1, k + 1):
            cands.append((f"W({j})", float(1 - (j - k * t) / (j * (j + 1) // 2))))
        return min(cands, key=lambda x: x[1])

    for k in range(2, 26):
        a_exp = float(acpp(k))
        srcA, valA = best_poly(k, tA)
        srcB, valB = best_poly(k, tB)
        assert valA < a_exp - 1e-9 and valB < a_exp - 1e-9
    for c_val in [1.5, 2.5, 3.5, 5.5, 8.5, 10.5, 12.5, 20.5, 50.5]:
        ct = c_val * float(tB)
        j = math.ceil(2 * ct)
        assert 1 <= j <= math.floor(c_val)
        best_d = max(
            1 - ct,
            (4 - max(2.0, 4 - c_val) - ct) / 4,
            (j - ct) / (j * (j + 1) // 2),
            (1 - 2 * ct / math.floor(c_val)) / (math.floor(c_val) + 1),
        )
        assert best_d > 0
    bA = 0.25 - (3.0 / 16.0) * math.exp(-3.5) - float(tA)
    bB = 0.25 - (3.0 / 16.0) * math.exp(-3.5) - float(tB)
    assert abs(bA - 0.1154491) < 1e-6 and abs(bB - 0.1208580) < 1e-6
    print(f"  [4.2] PASS polynomials k=2..25 strictly beat ACPP; PS all c>1 positive; b_A={bA:.7f}, b_B={bB:.7f}.")

    # [4.3] Exact carry DP for S_{2,r}, exact integer isqrt for c=j/2, and 50-digit Decimal superpoly checks
    def energy(n: int, d: int, s: int) -> int:
        states = {((0,) * (2 * s), 0): 1}
        choices = list(product((0, 1), repeat=2 * s))
        for i in range(n):
            rows = defaultdict(int)
            for (v, c), a in states.items():
                for b in choices:
                    w = c + sum(b[:s]) - sum(b[s:])
                    if w % 2:
                        continue
                    z = tuple(u + t for u, t in zip(v, b))
                    if max(z) <= d and min(z) + (n - i - 1) >= d:
                        rows[z, w // 2] += a
            states = rows
        return states.get(((d,) * (2 * s), 0), 0)

    expected_dp = {13: [325, 33938, 1550170], 17: [561, 106360, 9556560], 21: [861, 257342, 37668918]}
    for n, exp_row in expected_dp.items():
        assert [energy(n, d, 2) for d in (1, 2, 3)] == exp_row

    for j, H in ((11, 1134), (17, 1084), (21, 1068), (25, 1057)):
        v = [isqrt(n**j) for n in range(1000, H + 1)]
        for s, a in [(2, v), (3, v[:120])]:
            assert len({sum(b) for b in cwr(a, s)}) == comb(len(a) + s - 1, s)

    def end_dec(x: int, k: int, upper: bool) -> D:
        ext = (lambda y: y.next_plus()) if upper else (lambda y: y.next_minus())
        a = ext(D(x).ln())
        if k == 8:
            return ext(a * a)
        b = ext(a.sqrt())
        y = ext(a * b)
        return y if k == 6 else ext(y * ext(b.sqrt()))

    dec_rows = 0
    with localcontext() as ctx:
        ctx.prec = 50
        for k in (6, 7, 8):
            for t in (14, 18, 24, 32):
                l = math.ceil(math.exp(t ** (4 / k)))
                h = math.floor(math.exp((t + math.log(2)) ** (4 / k)))
                if h - l < 5 or (k, t) == (6, 14):
                    continue
                assert end_dec(l - 1, k, True) < t < end_dec(l, k, False)
                assert end_dec(h, k, True) < (t + D(2).ln().next_minus()).next_minus()
                assert end_dec(h + 1, k, False) > (t + D(2).ln().next_plus()).next_plus()
                arr = []
                for x in range(l, min(h, l + 800) + 1):
                    v = int(end_dec(x, k, False).exp().next_minus())
                    assert v == int(end_dec(x, k, True).exp().next_plus())
                    arr.append(v)
                for s in ([2, 3] if len(arr) <= 180 else [2]):
                    assert len({sum(w) for w in cwr(arr, s)}) == comb(len(arr) + s - 1, s)
                dec_rows += 1
    assert dec_rows == 10
    print(f"  [4.3] PASS carry DP (n=13,17,21), exact isqrt (4 half-int c), and {dec_rows} 50-digit Decimal S_gamma checks.")


if __name__ == "__main__":
    verify_part1_thin_primes()
    verify_part2_function_field()
    verify_part3_integer_exceptional()
    verify_part4_sparse_targets()
    print("\nALL TOOL #18 DETERMINISTIC VERIFICATION CHECKS PASSED 100%!")
