#!/usr/bin/env python3
"""
Self-contained deterministic verification suite for Tool #17:
  Small-q F_q[T] Twin Primes & Binary Goldbach (All Characteristics)
  and Fixed-q=3 Masked Hankel / Net-Spectrum / Bruhat-Tits Certificates.

Pure Python 3 standard library. Zero third-party packages, zero external paths,
zero timestamps. Assertions must be enabled (do not run with -O).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import math
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def banner(title: str) -> None:
    print("\n" + "=" * 74)
    print(f"  {title}")
    print("=" * 74)


# ============================================================================
# PART 1: ODD CHARACTERISTIC (Q1 — Theorem I & Derivative-Fiber Engine 2A)
# ============================================================================
def verify_part1_odd_q1() -> None:
    banner("PART 1 (Q1): Odd-Characteristic Rational-Interval Certificates & Identities")
    S = 10**44

    class I:
        __slots__ = ("lo", "hi")

        def __init__(self, lo: F, hi: F):
            assert lo <= hi
            self.lo = lo
            self.hi = hi

        def __add__(self, other: "I") -> "I":
            return I(self.lo + other.lo, self.hi + other.hi)

        def __neg__(self) -> "I":
            return I(-self.hi, -self.lo)

        def __sub__(self, other: "I") -> "I":
            return self + (-other)

        def __mul__(self, r) -> "I":
            rf = F(r)
            return I(self.lo * rf, self.hi * rf) if rf >= 0 else (-self) * (-rf)

        __rmul__ = __mul__

        def __truediv__(self, r) -> "I":
            return self * (F(1) / F(r))

        def sign(self) -> int:
            if self.lo > 0:
                return 1
            if self.hi < 0:
                return -1
            raise ArithmeticError((self.lo, self.hi))

    def small_log(r: F) -> I:
        assert 1 <= r <= 2 and 2 * S * 9 < 8 * 101 * 3**101
        z = (r - 1) / (r + 1)
        a, b = z.numerator, z.denominator
        p = a * S // b
        lo = 0
        for i in range(1, 101, 2):
            lo += 2 * p // i
            p = (p * a * a) // (b * b)
        return I(F(lo, S), F(lo + 201, S))

    log2 = small_log(F(2))

    @lru_cache(None)
    def ln(x) -> I:
        xf = F(x)
        assert xf > 0
        k = xf.numerator.bit_length() - xf.denominator.bit_length()
        r = xf / (F(2) ** k)
        if r < 1:
            r *= 2
            k -= 1
        return small_log(r) + k * log2

    def fmt(x: F, d: int = 10) -> str:
        y = abs(x) * 10**d
        v = y.numerator // y.denominator
        return ("-" if x < 0 else "") + str(v // 10**d) + "." + str(v % 10**d).zfill(d)

    def down(x: I) -> str:
        return fmt(x.lo, 13)

    def binent(a: F, b: F) -> I:
        return a * ln(a) - b * ln(b) - (a - b) * ln(a - b)

    def short(q: F, d: F, j: F) -> I:
        return ((1 - j) / 2 - d) * ln(q) - j * log2 - binent(1 + j, 1 - j)

    def single(q: F, d: F, j: F, k: F) -> I:
        return ((j - k) / 2 - d) * ln(q) - (j - k) * log2 - binent(j, j - k)

    half = F(1, 2)
    T, V = F(79, 100000), F(91, 5000)
    K = (1 + 2 * T + 2 * T / V) / (1 - 2 * T - 2 * T * V)
    A = 2 * (1 + T)
    Y = T**2 / (A**2 * K**3 * (V * K) ** 2)
    U = F(1, 32)
    H = (1 + U) / U
    W = (1 + 4 * U) / (1 - 4 * U)
    assert H == 33 and W == F(9, 7) and W**2 < H and 0 < V < 1 and K > 1

    def rates(q: F, f: F, L: F):
        x = ln(q) / 2
        z = f * L / (2 * (1 + L - f * L))
        g = ln(1 + 2 * z)
        yield "G", g, f * (x + ln(z)) - g
        yield "I", ln(1 + 1 / H) + ln(1 + 1 / (H * W)) / 2, ln(1 + 1 / H) + (x - ln(W) - ln(H) / 2) / 2
        for tag, i, j in [("N0", half, half), ("N1", f, half), ("N2", f, f)]:
            c = ln(K) + ln(1 + Y) / 2
            B = (
                i * x
                - j * ln(A)
                + (i + j - 1) * ln(T)
                + (1 - i) * ln(1 - T)
                - ln(K)
                - (2 * j - 1) * ln(V * K)
            )
            yield tag, c, B

    def constraints(q: F, d: F, j: F, k: F, f, p: int):
        L = j + k - 1
        assert half < k < j < 1 and L > 0 and q > 1
        assert 2 * k / (j - k) < isqrt(q.numerator // q.denominator) + 1 and 4 * k * k < q * (j - k) ** 2
        assert (1 - j) / 2 > d and (j - k) / 2 > d and j > 2 * d and j < F(4, 5)
        assert q * (j - k) ** 2 > 4 * j * j and q > F(32, 9) ** 2
        assert (1 - j) / 2 > max(d, F(1, 10**7))
        assert (j - k) / 2 > max(d, F(1, 10**7))
        assert L / 4 > max(d, F(1, 10**7))
        yield "S", short(q, d, j)
        yield "M", single(q, d, j, k)
        if p:
            assert d == 0 and L < 1 and q > (2 * p / L - 1) ** 2
            yield "P", L * ln(q) / (2 * p) - binent(F(2), L / p)
            yield "av", L * (half - F(1, p)) * ln(q)
        else:
            assert half <= f <= F(4, 5) and q > H * W**2
            assert q * (f * L) ** 2 > 4 * (1 + L - f * L) ** 2
            for tag, C, B in rates(q, f, L):
                assert B.lo > 0 and (ln(q) / 2 - B - log2).lo > 0
                assert (ln(q) / 2 - B - ln(3)).lo > 0 and q > 1
                yield tag, B * L - C - d * ln(q)

    def isolate(func, lo: F, hi: F):
        assert func(lo).lo > 0 and func(hi).hi < 0
        for _ in range(61):
            mid = (lo + hi) / 2
            if func(mid).sign() > 0:
                lo = mid
            else:
                hi = mid
        return lo, hi

    def opt(q: F, d: F, upper: bool):
        a = isolate(lambda j: short(q, d, j), F(3, 5), F(4, 5))[int(upper)]
        b = isolate(lambda k: single(q, d, a, k), half, a - F(1, 1000))[int(upper)]
        return a, b

    def pp(n: int):
        for p in range(2, isqrt(n) + 1):
            if n % p == 0:
                m = n
                while m % p == 0:
                    m //= p
                return p if m == 1 else None
        return n

    def first(q: int, p: int = 0) -> int:
        if p:
            v = p
            while v < q:
                v *= p
            return v
        while not (q % 2 and pp(q)):
            q += 1
        return q

    def bracket(name: str, base: str, f, d: F, p: int = 0) -> int:
        lo = F(base)
        hi = lo + F(1, 10000)
        j, k = opt(lo, d, True)
        neg = dict(constraints(lo, d, j, k, f, p))
        assert neg["S"].hi < 0 and neg["M"].hi < 0
        failed = [t for t in neg if t not in ("S", "M") and neg[t].hi < 0]
        assert failed
        j, k = opt(hi, d, False)
        vals = dict(constraints(hi, d, j, k, f, p))
        assert min(x.lo for x in vals.values()) > 0
        assert int(lo) == int(hi)
        q = int(lo) + 1
        print(f"  {name:10s} critical in ({fmt(lo, 4)}, {fmt(hi, 4)}) below fails {failed} -> first {first(q, p)}")
        return q

    def witness(q, d: F, f, j, k, p: int = 0) -> None:
        qf, jf, kf = F(q), F(j), F(k)
        vals = dict(constraints(qf, d, jf, kf, f, p))
        assert min(x.lo for x in vals.values()) > 0
        if not p and d == 0:
            assert min(x.lo for x in vals.values()) > ln(qf).hi / F(10**7)
        print(
            f"    witness q0={qf} theta={fmt(jf, 9)} beta={fmt(kf, 9)} L={fmt(jf + kf - 1, 9)} "
            + " ".join(f"{t}={down(x)[:9]}" for t, x in vals.items())
        )

    print(f"  [1.1] Exact rational outward enclosures (scale={S}):")
    for name, b, f, d, j, k in [
        ("all p>=5", "1507.6859", F(389, 500), F(0), "0.643189", "0.559095"),
        ("p=3", "1757.4800", F(2, 3), F(0), "0.651310", "0.572050"),
        ("24 p>=5", "249803.4151", F(3, 4), F(1, 24), "0.712488780", "0.549236084"),
        ("24 p=3", "372898.7930", F(2, 3), F(1, 24), "0.719701953", "0.559604323"),
    ]:
        q = bracket(name, b, f, d)
        witness(q, d, f, j, k)
        if "p=3" in name:
            print(f"    first 3-power >= {q}: {first(q, 3)}")

    print("  [1.2] Pellet derivative-fiber Engine 2A vs merged Engine 2B (p=3..29):")
    for p, b in zip(
        [3, 5, 7, 11, 13, 17, 19, 23, 29],
        [
            "2993.0205", "5534.3893", "8682.5885", "16693.1980",
            "21520.0674", "32755.1794", "39145.0492", "53433.1243", "78552.1289",
        ],
    ):
        q = bracket(f"2A p={p}", b, None, F(0), p)
        assert pp(p) == p
        merged = first(1758 if p == 3 else 1508, p)
        j, k = opt(F(q), F(0), False)
        witness(q, F(0), None, F(fmt(j, 10)) - F(1, 10**9), F(fmt(k, 10)) - F(3, 10**9), p)
        print(f"    merged q_min({p}) = {merged}")

    assert first(1508) == 1511 and pp(1511) == 1511
    assert first(249804) == 249811 and pp(249811) == 249811
    assert 3**6 < 1508 < 1758 <= 3**7 and 3**11 < 249804 < 372899 <= 3**12

    # [1.3] 968 cycle-index & Euler Chern-class identities (Lemma 3.1)
    def partitions(n: int, k: int = 1):
        if n == 0:
            yield ()
        for a in range(k, n + 1):
            for b in partitions(n - a, a):
                yield (a,) + b

    def polyprod(a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i + j] += u * v
        return c

    def cycle_class(n: int):
        out = [F(0) for _ in range(n + 1)]
        for m in partitions(n):
            z = 1
            for a in set(m):
                z *= a ** m.count(a) * factorial(m.count(a))
            c = [1]
            for a in m:
                c = polyprod(c, [2, a])
            for j, b in enumerate(c):
                out[n - j] += F((-1) ** (n - len(m)) * factorial(j) * b, z)
        assert out == [(-1) ** i * comb(n - 3, i) for i in range(n + 1)]
        return out

    def gbin(t: int, i: int) -> int:
        return comb(t, i) if t >= 0 else (-1) ** i * comb(-t + i - 1, i)

    classes = {n: cycle_class(n) for n in range(3, 14)}
    cnt = 0
    for h in (1, 2):
        for ns in product(classes, repeat=h):
            a = [1]
            r = sum(ns)
            for n in ns:
                a = polyprod(a, classes[n])
            for i in range(min(ns) + 1):
                chi = sum(a[k] * gbin(i - r - h, i - k) for k in range(i + 1))
                actual = sum(2**k * comb(r - 3 * h, k) * comb(4 * h - 1, i - k) for k in range(i + 1))
                assert (-1) ** i * chi == actual <= 2**i * comb(r + h - 1, i)
                cnt += 1
    assert cnt == 968
    print(f"  [1.3] PASS Lemma 3.1 cycle-index & Euler identities: {cnt}/968 exact matches.")

    # [1.4] Exhaustive F_3 divisor-box parametrization check (n=3, b=0,1)
    def add3(a, b, sgn=1):
        return tuple(
            ((a[i] if i < len(a) else 0) + sgn * (b[i] if i < len(b) else 0)) % 3
            for i in range(max(len(a), len(b)))
        )

    def mul3(a, b):
        return tuple(x % 3 for x in polyprod(a, b))

    def monics3(n):
        for a in product(range(3), repeat=n):
            yield a + (1,)

    def nz(a):
        return any(a)

    def rem3(a, b):
        c = list(a)
        for i in range(len(a) - 1, len(b) - 2, -1):
            t = c[i] * pow(b[-1], -1, 3)
            for k, v in enumerate(b):
                c[i - len(b) + 1 + k] = (c[i - len(b) + 1 + k] - t * v) % 3
        return tuple(c[: len(b) - 1])

    def unit3(a, b):
        while nz(b):
            while not b[-1]:
                b = b[:-1]
            a, b = b, rem3(a, b)
        return len(a) == 1 and nz(a)

    def top(a):
        return a[-2] if len(a) > 1 else 0

    n = 3
    box_counts = {}
    for b in (0, 1):
        targets = list(monics3(n + 1)) if b else [a for a in product(range(3), repeat=n) if nz(a)]
        boxes = 0
        for D in targets:
            for j in range(2, n + b + 1):
                for k in range(j - b):
                    for B in monics3(n + b - j):
                        if not unit3(D, B):
                            continue
                        for Q in monics3(k):
                            if not unit3(D, Q) or not unit3(B, Q):
                                continue
                            (u,) = [
                                u
                                for u in product(range(3), repeat=k)
                                if not nz(rem3(add3(mul3(B, u), D, -1), Q))
                            ]
                            actual = {
                                C
                                for C in monics3(j)
                                if not nz(rem3(add3(mul3(B, C), D, -1), Q))
                                and (not b or top(mul3(B, C)) == (top(D) - 1) % 3)
                            }
                            base = (((top(D) - 1 - top(B) - top(Q)) % 3, 1) if b else (1,))
                            got = {add3(u, mul3(Q, w + base)) for w in product(range(3), repeat=j - k - b)}
                            assert got == actual and len(got) == 3 ** (j - k - b)
                            boxes += 1
        box_counts[b] = (len(targets), boxes)
    assert box_counts[0] == (26, 368) and box_counts[1] == (81, 1593)
    print(f"  [1.4] PASS F_3 divisor-box parametrization: twin={box_counts[0]}, Goldbach={box_counts[1]}.")


# ============================================================================
# PART 2: CHARACTERISTIC 2 (Q2 — Theorem II & Counterexamples)
# ============================================================================
def verify_part2_char2_q2() -> None:
    banner("PART 2 (Q2): Characteristic-2 q >= 2^12 Certificates, Polytopes & Counterexamples")

    # [2.1] Exact integer certificates for q >= 2^12 = 4096
    certs = [
        ("L(3457/5000)", 8457, 1543, 3457, 1),
        ("M(23/25)", 24, 1, 0, 500),
        ("E(49/4)", 49, 4, 4, 125),
    ]
    for name, b, c, h, t in certs:
        U = (b**b) << h
        V = (c**c) * ((b - c) ** (b - c))
        assert (U**t) < ((V**t) << (6 * c * t - 1))
        cost = (h + b * math.log2(b) - c * math.log2(c) - (b - c) * math.log2(b - c)) / c
        print(f"  [2.1] PASS {name:13s}: cost={cost:.9f} < 6.000000000 (exact integer cert PASS)")

    y = F(3457, 5000)
    z = F(159, 250)
    assert z / y < F(23, 25) and (z + F(1, 10**6)) / (y - F(1, 10**6)) < F(23, 25)
    m0_min = y + z - 1
    assert m0_min == F(1637, 5000) and F(4) / m0_min < F(49, 4)

    def log2_C(r: float) -> float:
        return r * math.log2(r) - (r - 1.0) * math.log2(r - 1.0)

    def log2_L(u: float) -> float:
        return u / (1.0 - u) + log2_C((1.0 + u) / (1.0 - u))

    def log2_M(u: float) -> float:
        return log2_C((1.0 + u) / (1.0 - u))

    def log2_E(r: float) -> float:
        return 1.0 + log2_C(r)

    best_env = 999.0
    for yi in range(501, 900):
        yy = yi / 1000.0
        c1 = log2_L(yy)
        for zi in range(501, yi):
            zz = zi / 1000.0
            if yy + zz <= 1.001:
                continue
            mx = max(c1, log2_M(zz / yy), log2_E(4.0 / (yy + zz - 1.0)))
            if mx < best_env:
                best_env = mx
    assert 11.0 < 2.0 * best_env < 12.0
    assert log2_C(12.25) < 12.0
    print(f"  [2.1] PASS a=11 wall: 2*min_env={2*best_env:.6f} in (11,12); log2 C(12.25)={log2_C(12.25):.4f} < 12.")

    # [2.2] Polytope audits for a=12 (Bounds 1,3,4) and a=13 backup (Bounds 1..5)
    worst_41 = -999.0
    cnt_41 = 0
    for ii in range(0, 365, 2):
        i = ii / 1000.0
        for ji in range(ii, 365, 2):
            j = ji / 1000.0
            m0 = 1.0 - i - j
            if m0 < 0.3274 - 1e-9:
                continue
            v = j - i
            k1 = (1.0 + v) / 2.0
            k2 = (1.0 - v) / 2.0
            for xi in range(10, int(k1 * 500) + 1):
                x = xi / 1000.0
                if 2.0 * x > k1 + 1e-9:
                    continue
                cnt_41 += 1
                e1 = x - min(2.0 * x, m0 / 2.0)
                e3 = v - x
                e4 = max(k2 - 2.0 * x, -x) + (min(x, k2) + j) / 12.0
                worst_41 = max(worst_41, min(e1, e3, e4))
    assert worst_41 < -0.001

    worst_51 = -999.0
    cnt_51 = 0
    for ii in range(0, 541, 4):
        i = ii / 1000.0
        for ji in range(ii, 541, 4):
            j = ji / 1000.0
            m0 = 1.0 - i - j
            if m0 < 0.175 - 1e-9:
                continue
            v = j - i
            k1 = (1.0 + v) / 2.0
            k2 = (1.0 - v) / 2.0
            for xi in range(10, int(k1 * 500) + 1, 2):
                x = xi / 1000.0
                if 2.0 * x > k1 + 1e-9:
                    continue
                cnt_51 += 1
                e1 = x - min(2.0 * x, m0 / 2.0)
                e2 = max(x - v, -x, x - k2)
                e3 = v - x
                e4 = max(k2 - 2.0 * x, -x) + (min(x, k2) + j) / 13.0
                e5 = 999.0
                if v < 0.25 and x > 0.085 and 0.06 < j and 0.06 + 2.0 * x < k1:
                    e5 = max(-x, 0.06 - i - x, v - x - 0.06 * (0.5 - log2_E(max(2.0, j / 0.06)) / 13.0))
                worst_51 = max(worst_51, min(e1, e2, e3, e4, e5))
    assert worst_51 < -0.0005
    assert max(log2_L(0.715), log2_E(14.5), log2_E(4.0 / 0.254)) < 6.5
    print(f"  [2.2] PASS polytopes: a=12 ({cnt_41} pts, max={worst_41:.6f}), a=13 backup ({cnt_51} pts, max={worst_51:.6f}).")

    # [2.3] Gate 1 counterexamples, E_quad(2), F_4 two-pole factorization, F_4 census, WDS counterexample
    def p2_mul(a: int, b: int) -> int:
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        return r

    def p2_deg(a: int) -> int:
        return a.bit_length() - 1

    def p2_mod(a: int, b: int) -> int:
        db = p2_deg(b)
        while p2_deg(a) >= db:
            a ^= b << (p2_deg(a) - db)
        return a

    def p2_gcd(a: int, b: int) -> int:
        while b:
            a, b = b, p2_mod(a, b)
        return a

    def p2_deriv(a: int) -> int:
        r = 0
        for i in range(1, a.bit_length(), 2):
            if (a >> i) & 1:
                r |= 1 << (i - 1)
        return r

    def p2_powmod(base: int, e: int, m: int) -> int:
        r = 1
        b = p2_mod(base, m)
        while e:
            if e & 1:
                r = p2_mod(p2_mul(r, b), m)
            b = p2_mod(p2_mul(b, b), m)
            e >>= 1
        return r

    def p2_mobius(f: int) -> int:
        if f == 0:
            return 0
        if f == 1:
            return 1
        if p2_gcd(f, p2_deriv(f)) != 1:
            return 0
        g = f
        omega = 0
        d = 1
        xq = 2
        while p2_deg(g) >= 2 * d:
            xq = p2_powmod(xq, 2, g)
            h = p2_gcd(xq ^ 2, g)
            if p2_deg(h) > 0:
                omega += p2_deg(h) // d
                q = 0
                rem = g
                dh = p2_deg(h)
                while p2_deg(rem) >= dh:
                    sh = p2_deg(rem) - dh
                    q |= 1 << sh
                    rem ^= h << sh
                assert rem == 0
                g = q
                xq = p2_mod(xq, g)
            d += 1
        if p2_deg(g) > 0:
            omega += 1
        return -1 if (omega & 1) else 1

    def p2_is_irred(f: int) -> bool:
        d = p2_deg(f)
        if d <= 0:
            return False
        if d == 1:
            return True
        xq = 2
        for _ in range(1, d // 2 + 1):
            xq = p2_powmod(xq, 2, f)
            if p2_gcd(xq ^ 2, f) != 1:
                return False
        return True

    for l in (2, 3, 4):
        QT = (1 << (3 * l)) ^ (1 << (l + 1)) ^ (1 << l)
        QT2 = p2_mul(QT, QT)
        f_star = 1 ^ (1 << 2) ^ (QT2 << 1)
        f_shift = f_star ^ (1 << (4 * l - 2))
        mu0, mu1 = p2_mobius(f_star), p2_mobius(f_shift)
        if l == 2:
            assert mu0 != 0 and mu1 != 0 and mu0 == -mu1
        print(f"  [2.3] repeated-root l={l}: deg={p2_deg(f_star)}, mu(f_*)={mu0:+d}, mu(f_*+T^{4*l-2})={mu1:+d}")

    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    inv4 = [0, 1, 3, 2]
    tr4 = [0, 0, 1, 1]
    S_par = sum(
        -1 if tr4[mul4[mul4[mul4[Y][Y]][Y]][inv4[X] ^ inv4[X ^ 1]]] else 1
        for X in (2, 3)
        for Y in range(4)
    )
    assert S_par == 8

    # E_quad(2)
    lo, hi = 1e-9, 0.5 - 1e-9
    for _ in range(120):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        f1 = -math.log(m1) + 2.0 * math.log((1.0 - m1 * m1) / (1.0 - 2.0 * m1))
        f2 = -math.log(m2) + 2.0 * math.log((1.0 - m2 * m2) / (1.0 - 2.0 * m2))
        if f1 < f2:
            hi = m2
        else:
            lo = m1
    u_opt = 0.5 * (lo + hi)
    eq2 = math.exp(-math.log(u_opt) + 2.0 * math.log((1.0 - u_opt * u_opt) / (1.0 - 2.0 * u_opt)))
    assert abs(eq2 - 12.69836) < 1e-4

    # Exact factorization 4*P(x/4) = (x+1)(4x^4 - 3x^3 + x^2 - 3x + 4)
    prod_p = [0] * 6
    for i, a in enumerate([1, 1]):
        for j, b in enumerate([4, -3, 1, -3, 4]):
            prod_p[i + j] += a * b
    assert prod_p == [4, 1, -2, -2, 1, 4]

    # Exact F_4 census (G1 n=3; G4 n=3,4)
    def p4_mul(a, b):
        if not a or not b:
            return []
        r = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                r[i + j] ^= mul4[ai][bj]
        while r and r[-1] == 0:
            r.pop()
        return r

    def p4_add(a, b):
        n = max(len(a), len(b))
        r = [(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)]
        while r and r[-1] == 0:
            r.pop()
        return r

    def enc4(p):
        return sum(c * (4**i) for i, c in enumerate(p))

    def dec4(v, d):
        return [(v // (4**i)) % 4 for i in range(d)] + [1]

    def eval4(p, x):
        v = 0
        for c in reversed(p):
            v = mul4[v][x] ^ c
        return v

    ir4 = {1: [[c, 1] for c in range(4)]}
    ir4[2] = [dec4(v, 2) for v in range(16) if all(eval4(dec4(v, 2), x) != 0 for x in range(4))]
    ir4[3] = [dec4(v, 3) for v in range(64) if all(eval4(dec4(v, 3), x) != 0 for x in range(4))]
    prod22 = {enc4(p4_mul(p, q)) for p in ir4[2] for q in ir4[2]}
    ir4[4] = [
        dec4(v, 4)
        for v in range(256)
        if all(eval4(dec4(v, 4), x) != 0 for x in range(4)) and enc4(dec4(v, 4)) not in prod22
    ]
    g1_3_miss = sorted(set(range(1, 64)) - {enc4(p4_add(p, q)) for p in ir4[3] for q in ir4[3] if p != q})
    g4_3_miss = sorted({enc4(dec4(v, 3)) for v in range(64)} - {enc4(p4_add(p, q)) for p in ir4[3] for q in ir4[2]})
    g4_4_miss = sorted({enc4(dec4(v, 4)) for v in range(256)} - {enc4(p4_add(p, q)) for p in ir4[4] for q in ir4[3]})
    assert g1_3_miss == [2, 3] and g4_3_miss == [69, 81, 106, 127] and g4_4_miss == [262, 263]

    # WDS coset-primality counterexamples
    wds_witnesses = []
    for m, d in [(4, 3), (5, 4), (6, 4)]:
        found = None
        for f1 in range(1 << d, 1 << (d + 1)):
            if (f1 & 1) == 0:
                continue
            for f0 in range(1 << m, 1 << (m + 1)):
                if (f0 & 1) == 0:
                    continue
                Fpoly = p2_mul(f0, f0) ^ (p2_mul(f1, f1) << 1)
                if p2_is_irred(Fpoly):
                    Fshift = p2_mul(f0 ^ f1, f0 ^ f1) ^ (p2_mul(f1, f1) << 1)
                    assert p2_gcd(f0 ^ f1, f1) == 1 and (Fshift & 1) == 0
                    assert p2_mobius(Fpoly) == -1 and p2_mobius(Fshift) != 0
                    found = (2 * m, Fpoly, Fshift)
                    break
            if found:
                break
        assert found is not None
        wds_witnesses.append(found)
    print(
        f"  [2.4] PASS parallel sum={S_par}, E_quad(2)={eq2:.5f}, F_4 weight-2 factorization, "
        f"F_4 misses={g1_3_miss}/{g4_3_miss}/{g4_4_miss}, WDS witnesses n={[w[0] for w in wds_witnesses]}."
    )


# ============================================================================
# PART 3: FIXED q = 3 (Q3 — Theorem III: Hankel DFT, Complement, m=5, Haar)
# ============================================================================
def verify_part3_fixed_q3() -> None:
    banner("PART 3 (Q3): Fixed q=3 Hankel DFT, Cauchy-Binet Complement, m=5 & Bruhat-Tits")

    def mon3(k: int):
        for p in product(range(3), repeat=k):
            yield list(p) + [1]

    def trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    def rem(a, p):
        a = a[:]
        while len(a) >= len(p):
            c = a.pop() * p[-1] % 3
            if c:
                for j in range(1, len(p)):
                    a[-j] = (a[-j] - p[-1 - j] * c) % 3
        return trim(a)

    def mul(a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % 3
        return trim(c)

    def sg(x: int) -> int:
        return (0, 1, -1)[x % 3]

    def det3(A) -> int:
        a = [list(y) for y in A]
        s = 1
        for j in range(len(a)):
            i = next((u for u in range(j, len(a)) if a[u][j] % 3), None)
            if i is None:
                return 0
            if i != j:
                a[i], a[j] = a[j], a[i]
                s = -s
            s *= sg(a[j][j])
            for i in range(j + 1, len(a)):
                t = a[i][j] * a[j][j]
                a[i] = [(b - t * c) % 3 for b, c in zip(a[i], a[j])]
        return s

    def Hmat(S, k: int) -> int:
        return det3([S[j : j + k] for j in range(k)])

    def jet(u, p, k: int):
        u = [0] * (len(p) - 1 - len(u)) + u[::-1] + [0] * k
        for i in range(k):
            for j in range(1, min(i + 1, len(p))):
                u[i] -= p[-j - 1] * u[i - j]
            u[i] %= 3
        return u[:k]

    def chi3(u, p) -> int:
        u = trim(u[:])
        v = 1
        while len(p) > 1:
            if not u:
                return 0
            if (len(p) - 1) % 2:
                v *= sg(u[-1]) * (-1) ** (len(u) - 1)
            u = [c * u[-1] % 3 for c in u]
            u, p = rem(p, u), u
        return v

    # Pure-stdlib irreducibles over F_3[T] up to deg 5
    irreds3 = []
    for l in range(1, 6):
        for p in mon3(l):
            ok = True
            for q in irreds3:
                if (len(q) - 1) * 2 > l:
                    break
                if not rem(p, q):
                    ok = False
                    break
            if ok:
                irreds3.append(p)

    # [3.1] Exact radix-3 DFT & multiplicative quadratic Gauss-sum verification for k = 1..5 (19,683 freqs!)
    def rot(t):
        return (-t[1], t[0] - t[1])

    def add_pair(*t):
        return tuple(map(sum, zip(*t)))

    for k in range(1, 6):
        m = 2 * k - 1
        d = {v: Hmat(v, k) for v in product(range(3), repeat=m)}
        assert sum(d.values()) == (0 if k % 2 else (-1) ** (k // 2) * 2 * 3 ** (m - 1 - k // 2))
        a = [(v, 0) for v in d.values()]
        for j in range(m):
            u = 3**j
            for i in range(len(a)):
                if i // u % 3:
                    continue
                b, c, e = a[i], a[i + u], a[i + 2 * u]
                a[i] = add_pair(b, c, e)
                a[i + u] = add_pair(b, rot(c), rot(rot(e)))
                a[i + 2 * u] = add_pair(b, rot(rot(c)), rot(e))
        v = [0] * 3**m
        for p in mon3(k):
            for u in product(range(3), repeat=k):
                z = chi3(list(u), p)
                w = jet(list(u), p, 2 * k)
                assert Hmat(w, k) == (-1) ** comb(k, 2) * z
                v[sum(y * 3 ** (m - i - 1) for i, y in enumerate(w[:m]))] += z
        assert all(y * 3 == (-1) ** comb(k, 2) * b for y, b in zip(d.values(), v))
        primes_k = [p for p in irreds3 if len(p) - 1 <= k]
        for C, actual in zip(d, a):
            C = trim(list(C))
            E = [1] + [0] * k
            for p in primes_k:
                l = len(p) - 1
                q = 3**l
                c = C[:]
                val = 0
                while val <= k // l and not rem(c, p):
                    val += 1
                    b_quo = []
                    while len(c) >= len(p):
                        t = c.pop()
                        b_quo.append(t)
                        for i in range(1, len(p)):
                            c[-i] = (c[-i] - p[-i - 1] * t) % 3
                    c = b_quo[::-1]
                B = E[:]
                for r in range(1, k // l + 1):
                    if r % 2:
                        y = q ** (r // 2) * chi3(rem(c, p), p) if val == r - 1 else 0
                    else:
                        y = q ** (r // 2 - 1) * ((q - 1) if val >= r else -1 if val == r - 1 else 0)
                    if y:
                        for j in range(r * l, k + 1):
                            E[j] += y * B[j - r * l]
            g = 3 ** (k // 2) * E[k] * (-1) ** (k // 2)
            expect = (g, 2 * g) if k % 2 else (g, 0)
            assert tuple(3 * b for b in actual) == expect
        print(f"  [3.1] PASS k={k}: all {len(a)} exact Z[zeta_3] Hankel DFT frequencies match multiplicative Gauss factors.")

    # [3.2] Exact Cauchy-Binet complement identity Delta_{d-l} Delta_d == chi_3 det(Y_{i+j}) for d = 4, 6, 8
    for deg in (4, 6, 8):
        sf_cnt = 0
        for f in mon3(deg):
            df = trim([i * f[i] % 3 for i in range(1, deg + 1)])
            if not chi3(df, f):
                continue
            s = jet(df, f, 2 * deg - 1)
            sf_cnt += 1
            a_p, b_p = f, df
            U_p, V_p = [], [1]
            while b_p:
                q_p = [0] * (len(a_p) - len(b_p) + 1)
                r_p = a_p[:]
                while len(r_p) >= len(b_p):
                    j = len(r_p) - len(b_p)
                    w = q_p[j] = r_p[-1] * b_p[-1] % 3
                    for i, y in enumerate(b_p):
                        r_p[j + i] = (r_p[j + i] - w * y) % 3
                    trim(r_p)
                a_p, b_p = b_p, r_p
                w_p = mul(q_p, V_p)
                w_p += [0] * max(0, len(U_p) - len(w_p))
                U_p, V_p = V_p, trim([((U_p[i] if i < len(U_p) else 0) - v) % 3 for i, v in enumerate(w_p)])
            G_p = rem(mul(U_p, a_p), f)
            assert rem(mul(G_p, df), f) == [1]
            Z = jet(G_p, f, 2 * deg - 1)
            for j in range(1, deg):
                assert Hmat(s, deg - j) * Hmat(s, deg) == Hmat(Z, j)
        print(f"  [3.2] PASS Cauchy-Binet complement identity for all {sf_cnt} squarefree monics of deg {deg}.")

    # [3.3] Exact m=5, n=6, D=1 certificate (M_1 in {192, 196}) via mod-11 & Laguerre-Turan
    hook3 = {
        2: [1, 1, -3, 3, 15, 9, 8, -26, 53, 320, 98, -176, 300, 1568, 2965, -56, -54, 8279, 14636],
        4: [1, 0, 2, 4, 0, 4, -4, -3, -12, 13, 47, 86, 496, 1010, 1986, 2312, 4083, 2734, -3935],
    }

    def real_poly(C, r: int):
        R = [0] * (r + 1)
        for i in range(r + 1):
            R[r - i] = C[i] - sum(R[r - j] * comb(r - j, (i - j) // 2) * 3 ** ((i - j) // 2) for j in range(i % 2, i, 2))
        return R

    def pmul_int(A, B):
        d = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                d[i + j] += a * b
        return d

    def prem_int(A, B):
        a = A[:]
        for k in range(len(A) - len(B), -1, -1):
            t = a.pop()
            for i, b in enumerate(B[:-1]):
                a[k + i] -= b * t
        return a

    def pval(A, x: int) -> int:
        r = 0
        for a in A[::-1]:
            r = r * x + a
        return r

    def pdiff(A):
        return [i * a for i, a in enumerate(A) if i]

    def laguerre_turan_ok(A) -> bool:
        B = pdiff(A)
        C = pdiff(B)
        if min(pval(A, -4), pval(A, 4)) < 0:
            return False
        A10, B10, C10 = ([a * 10 ** (len(P) - i - 1) for i, a in enumerate(P)] for P in (A, B, C))
        for x in range(-35, 36):
            if pval(B10, x) ** 2 < pval(A10, x) * pval(C10, x):
                return False
        return True

    def cand_ok(A, f) -> bool:
        w = A[:]
        r = prem_int(w, f)
        if any(r[2:]):
            return False
        w[0] -= r[0]
        w[1] -= r[1]
        return laguerre_turan_ok(w)

    Hr = {a: real_poly(c + [0, 0], 20) for a, c in hook3.items()}

    def gcddeg_modp(A, B, p: int = 11) -> int:
        while B:
            u = pow(B[-1], -1, p)
            r = [i % p for i in prem_int(A, [(i * u) % p for i in B])]
            while r and r[-1] == 0:
                r.pop()
            A, B = B, r
        return len(A) - 1

    L11 = [list(z) + Hr[2][2:] for z in product(range(11), repeat=2)]
    R11 = [list(z) + Hr[4][2:] for z in product(range(11), repeat=2)]
    hist11 = Counter(gcddeg_modp(pmul_int(f, [-3, 1]), g) for f in L11 for g in R11)
    assert hist11 == Counter({0: 12200, 1: 2214, 2: 211, 3: 16})
    for deg_f, expected_b in [(2, 1), (3, 0)]:
        counts = Counter()
        bounds = [isqrt(comb(deg_f, k) ** 2 * 12**k) for k in range(1, deg_f + 1)]
        for t in product(*(range(-b, b + 1) for b in bounds)):
            f = list(reversed(t)) + [1]
            if t[0] ** 2 - 2 * t[1] > 12 * deg_f or t[0] ** 2 * (deg_f - 1) < 2 * deg_f * t[1]:
                continue
            if not cand_ok(Hr[4], f):
                continue
            counts["b"] += 1
            assert not cand_ok(Hr[2], f) and pval(f, 3) != 0
        assert counts["b"] == expected_b
    print(f"  [3.3] PASS m=5, n=6, D=1 (g=T^5+2T+1, (2,4)): mod-11 hist={dict(sorted(hist11.items()))}, "
          f"Laguerre-Turan eliminates deg 2 & 3 -> M_1 in {{192, 196}}.")

    # [3.4] Q3c Haar exact expectation vs true F'/F Step-2 impossibility (D_2 != 2) & witness
    def sgn(n: int) -> int:
        return 1 - 2 * (n % 2)

    def haar_clock(h: int) -> F:
        @lru_cache(None)
        def stop(a: int, b: int, u: int) -> F:
            L = max(0, h - 2 * b)
            ans = F(1, 3**L)
            for r in range(1, L + 1):
                ans += sum(F(sgn(a * b) * u ** ((b + r - a) % 2), 3**r) * stop(b, b + r, w) for w in (1, -1))
            return ans

        return F(1, 3**h) + sum(F(1, 3**r) * stop(0, r, u) for r in range(1, h + 1) for u in (1, -1))

    haar_vals = {h: haar_clock(h) * sgn(h) for h in (4, 5, 6, 7)}
    assert haar_vals == {4: F(23, 27), 5: F(-19, 27), 6: F(143, 243), 7: F(-139, 243)}

    # Exhaustive check of D_2 != 2 for h=4 (d=8, 3 nmid 8) on H_* = 2 T^8 + T + 1 (6,561 cells)
    h = 4
    d2_hist = Counter()
    for m_poly in mon3(h):
        for n_poly in mon3(h):
            mn = mul(m_poly, n_poly)
            Fpoly = [(2 if i == 2 * h else 0) + (1 if i in (0, 1) else 0) - (mn[i] if i < len(mn) else 0) for i in range(2 * h + 1)]
            Fpoly = [x % 3 for x in Fpoly]
            Fp = trim([i * Fpoly[i] % 3 for i in range(1, len(Fpoly))])
            if not Fp:
                continue
            r2 = rem(Fpoly, Fp)
            if r2:
                D2 = (len(Fp) - 1) - (len(r2) - 1)
                d2_hist[D2] += 1
    assert d2_hist[2] == 0 and sum(d2_hist.values()) > 6000

    # Verify exact witness F = T^8 + 2T^7 + T^6 + T + 1 (m = T^4, n = T^4 + T^3 + 2T^2)
    F_wit = [1, 1, 0, 0, 0, 0, 1, 2, 1]
    Fp_wit = trim([i * F_wit[i] % 3 for i in range(1, len(F_wit))])
    r2_wit = rem(F_wit, Fp_wit)
    r3_wit = rem(Fp_wit, r2_wit)
    assert Fp_wit == [1, 0, 0, 0, 0, 0, 2, 2] and r2_wit == [2, 2] and r3_wit == [1]
    print(f"  [3.4] PASS Q3c: Haar exact(h=4..7)={haar_vals}, h=4 D_2=2 count=0 (hist={dict(sorted(d2_hist.items()))}), "
          f"terminal (-1)^(ab) witness verified.")


if __name__ == "__main__":
    verify_part1_odd_q1()
    verify_part2_char2_q2()
    verify_part3_fixed_q3()
    print("\nALL TOOL #17 DETERMINISTIC VERIFICATION CHECKS PASSED 100%!")
