"""Tool 12. Finite identities, numerical certificates and FI censuses."""

import sys
from collections import Counter, defaultdict
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    sys.exit("Verification requires assertions. Disable optimization.")

getcontext().prec = 62
PI = D("3.141592653589793238462643383279502884197169399375105820974944592")
X = 1 << 22
SMALL = 1 << 20


def section(i, title):
    print(f"\nMODULE {i} - {title}")


def dec(x):
    return D(x.numerator) / x.denominator


def chi(a, p):
    t = pow(a, (p - 1) // 2, p)
    return -1 if t == p - 1 else t


def divisors(n):
    for b in range(1, isqrt(n) + 1):
        if n % b == 0:
            yield b
            if b * b != n:
                yield n // b


def norm(x, y):
    return x * x + y * y


def q5(x, y):
    return 2 * x * x + 2 * x * y + 3 * y * y


def representations(form, limit):
    table = defaultdict(list)
    r = isqrt(limit)
    for x, y in product(range(-r, r + 1), repeat=2):
        n = form(x, y)
        if 1 <= n <= limit:
            table[n].append((x, y))
    return dict(table)


def factorizations():
    section(1, "Primitive ordered factorizations")
    gaussian = representations(norm, 2000)
    for d, limit in ((1, 2000), (5, 1000), (12, 600)):
        principal = (
            gaussian
            if d == 1
            else representations(lambda x, y: x * x + d * y * y, limit)
        )
        other = representations(
            q5 if d == 5 else lambda x, y: 4 * x * x + 3 * y * y, limit
        )
        targets = other if d == 12 else principal
        total = alternate = shared = 0
        for n, points in targets.items():
            if d != 1 and gcd(n, 2 * d) != 1:
                continue
            for ell, m in points:
                if gcd(ell, m) != 1 or (d != 1 and ell <= 0):
                    continue
                for b in divisors(n):
                    e = n // b
                    counts = []
                    # For (4,3) either factor can carry the nonprincipal class.
                    for i in range(1 if d == 1 else 2):
                        left = other if i else principal
                        right = other if (i ^ (d == 12)) else principal
                        hits = 0
                        for (x, y), (u, v) in product(
                            left.get(b, ()), right.get(e, ())
                        ):
                            if d == 12:
                                pair = (
                                    x * u + 3 * y * v,
                                    4 * v * x - u * y if i else 4 * y * u - x * v,
                                )
                            elif i:
                                pair = (
                                    2 * x * u + x * v + y * u + 3 * y * v,
                                    y * u - x * v,
                                )
                            else:
                                pair = (x * u + d * y * v, y * u - x * v)
                            if pair == (ell, m):
                                assert gcd(x, y) == gcd(u, v) == 1
                                hits += 1
                        counts.append(hits)
                    assert sorted(counts) == ([4] if d == 1 else [0, 2]), (
                        d,
                        n,
                        ell,
                        m,
                        b,
                        counts,
                    )
                    total += 1
                    alternate += counts[0] == 0
                    shared += gcd(b, e) > 1
        assert total > 0
        if d == 5:
            assert (total, alternate, shared) == (965, 376, 124)
            # Norm of x(1+sqrt(-5))+3y divided by the ideal norm.
            assert all(
                (x + 3 * y) ** 2 + 5 * x * x == 3 * q5(x, y)
                for group in other.values()
                for x, y in group
            )
        print(
            f" D={d} cases={total} alternate={alternate} shared={shared} mismatches=0"
        )

    for p in (5, 13, 17, 29, 37, 41):
        a, b = gaussian[p][0]
        r = next(
            i
            for i in range(1, p)
            if all(k == 1 or (p * p + i * i) % (k * k) for k in divisors(p * p + i * i))
        )
        x, y = a * p - b * r, b * p + a * r
        ell, m = x * a + y * b, y * a - x * b
        assert gcd(a, b) == 1 and norm(a, b) == p < ell == p * p
        assert m == p * r and gcd(ell, m) == p
        assert all(norm(x, y) % (k * k) for k in range(2, isqrt(norm(x, y)) + 1))
    print(" Prime-power converse fails in all six cases.")


@lru_cache(None)
def roots(n):
    def trig(k):
        t = 2 * PI * k / n
        c, s = D(1), t
        u, v = c, s
        for j in range(2, 102, 2):
            u *= -t * t / (j * (j - 1))
            v *= -t * t / (j * (j + 1))
            c += u
            s += v
        return c, s

    return [trig(i) for i in range(n)]


def lines():
    for q in (1, 2, 4, 8, 12, 15, 20):
        for a, b in ((1, 0), (0, 1), (1, 1), (2, 3), (3, 4), (1, q)):
            if gcd(norm(a, b), q) != 1:
                continue
            for k in (2, 7):
                kernel = {
                    i: ((3 * k + 1) ** 2 - i * i) ** 4 for i in range(-3 * k, 3 * k + 1)
                }
                data = {0: 1, k: 1}
                if k == 7:
                    data[2] = 3
                values = []
                clipped = 0
                for j in range(-3 * k, 4 * k + 1):
                    x, y = 1 - j * q * b, j * q * a
                    assert a * x + b * y == a and (norm(x, y) - 1) % q == 0
                    val = sum(w * data.get(j + i, 0) for i, w in kernel.items())
                    values.append(val)
                    if 1 <= norm(x, y) <= norm(1 - k * q * b, k * q * a):
                        clipped += val
                assert (
                    clipped < sum(values) == sum(kernel.values()) * sum(data.values())
                )
                assert sum(values) ** 2 <= len(values) * sum(v * v for v in values)
    assert all(2 * x % 4 == 0 for x in (-2, 2)) and 2 % 4 != 0

    # DFT on each residue fibre. Choose a period exceeding its support width.
    for q, a, b, s in ((2, 1, 2, 1), (4, 2, 1, 1), (8, 2, 3, 5), (12, 2, 3, 1)):
        data = {
            (x, y): 7 * x - 3 * y + x * y + 2
            for x, y in product(range(-4, 5), repeat=2)
        }

        def mask(f):
            return {z: v for z, v in f.items() if (norm(*z) * norm(a, b) - s) % q == 0}

        def average(f):
            out = Counter()
            for (x, y), v in f.items():
                for j, w in enumerate((2, 5, 6, 5, 2), -2):
                    out[x + j * q * a, y + j * q * b] += w * v
            return out

        pm = average(mask(data))
        assert pm == mask(average(data)) and pm
        fibres = defaultdict(list)
        for (x, y), v in mask(data).items():
            fibres[x % q, y % q].append((x // q, y // q, v))
        n = 19
        assert 4 * max(a, b) + 8 // q < n
        z = roots(n)
        energy = D(0)
        for i, j in product(range(n), repeat=2):
            t = a * i + b * j
            multiplier = 6 + 10 * z[t % n][0] + 4 * z[2 * t % n][0]
            for pts in fibres.values():
                re = im = D(0)
                for x, y, v in pts:
                    c, sn = z[(i * x + j * y) % n]
                    re += c * v
                    im += sn * v
                energy += multiplier**2 * norm(re, im)
        assert abs(energy / n**2 - sum(v * v for v in pm.values())) < D("1e-40")
    print(
        " (4.2) mass, commutation, clipping and step controls OK. (4.4) error < 1e-40"
    )
    for p, q, h in ((5, 125, 5), (5, 125, 25), (7, 49, 7)):
        lifts = sum(
            (norm(1 + x, y) - 1) % q == 0 for x, y in product(range(0, q, h), repeat=2)
        )
        assert lifts == q // h
        for size, ratio in (
            (h * h, Q(h, q)),
            (h * h - (h // p) ** 2, Q(h, q) * (1 - Q(1, p * p))),
        ):
            assert Q(lifts * size**2, q**4) / Q(size, q * q) == ratio
        print(f" (4.5+) q={q} h={h} full={Q(h, q)} strict={ratio}")


def density(d, q, a):
    if gcd(a, q) != 1:
        return Q(0)
    return prod((R_D_pe_formula(d, p, e, a) for p, e in factors(q)), start=Q(1))


def factors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def R_D_pe_formula(D: int, p: int, e: int, a: int) -> Q:
    """Exact closed form (4) and (6) for squarefree D >= 1."""
    if p == 2:
        if D % 2 == 1:
            if e == 1:
                return Q(1, 1)
            if e == 2:
                return Q(1, 1) if a % 4 == 1 else Q(0, 1)
            return Q(1, 2 ** (e - 2)) if a % 4 == 1 else Q(0, 1)
        else:
            if e == 1:
                return Q(1, 1)
            if e == 2:
                return Q(1, 2)
            return Q(1, 2 ** (e - 2)) if (a % 8 in (1, (1 + D) % 8)) else Q(0, 1)
    else:
        if D % p == 0:
            return Q(1 + chi(a, p), (p - 1) * (p ** (e - 1)))
        c = chi(-D, p)
        return Q(p - 1 - c - chi(D * a, p), (p - 1) * (p - 1 - c) * (p ** (e - 1)))


def local():
    worst = Q(0)
    for q in (12, 24, 60, 120):
        scale = 8 * q * prod(1 + Q(1, p) for p, _ in factors(q))
        groups = defaultdict(list)
        for x, y in product(range(q), repeat=2):
            s = norm(x, y) % q
            if gcd(s, q) == 1:
                groups[s].append((x, y))
        for pts in groups.values():
            for h in divisors(q):
                mx = max(Counter((x % h, y % h) for x, y in pts).values())
                worst = max(worst, mx * h / scale)
    assert 0 < worst <= 1
    for q in (2, 4, 8, 16, 32, 64, 3, 9, 27, 5, 25, 125, 7, 49, 13, 12, 24, 60, 120):
        counts = Counter(
            norm(x, y) % q for x in range(q) if gcd(x, q) == 1 for y in range(q)
        )
        mass = sum(v for a, v in counts.items() if gcd(a, q) == 1)
        if q == 5:
            assert counts[0] == 8 and density(1, 5, 0) == 0
        for a in range(q):
            if gcd(a, q) == 1:
                g = density(1, q, a)
                assert g == Q(counts[a], mass)
                for p, e in factors(q):
                    if p**e == q and e > 1:
                        assert g == (
                            Q(4 * int(a % 4 == 1), q)
                            if p == 2
                            else density(1, p, a) / p ** (e - 1)
                        )
    print(f" (1.1) max ratio={worst}. Unit densities, Hensel and S_5(0)=8 OK")

    for h, ref in (
        (2, 4),
        (4, 32),
        (5, 50),
        (8, 64),
        (9, 18),
        (16, 128),
        (25, 500),
        (27, 90),
        (32, 384),
        (64, 768),
        (125, 3250),
        (169, None),
    ):
        ((p, e),) = factors(h)
        # Unit scaling preserves the moment. These charts cover P^1(Z/h).
        dirs = [(1, t) for t in range(h)] + [(t, 1) for t in range(0, h, p)]
        for form in (norm, q5):
            if form == q5 and ref is None:
                continue
            groups = defaultdict(list)
            for x, y in product(range(h), repeat=2):
                s = form(x, y) % h
                if gcd(s, h) == 1 or (form == q5 and gcd(s, h) == 5):
                    groups[s].append((x, y))
            peak = 0
            for pts in groups.values():
                for a, b in dirs:
                    cnt = [0] * h
                    for x, y in pts:
                        cnt[(a * x + b * y) % h] += 1
                    moment = sum(v * v for v in cnt)
                    peak = max(peak, moment)
                    if form == norm and norm(a, b) % p == 0:
                        if p == 2:
                            assert not any(cnt[::2]) and max(cnt) <= 8
                        else:
                            assert all(v == int(i % p != 0) for i, v in enumerate(cnt))
            assert 0 < peak <= 64 * h * (e + 1) * gcd(h, 5) ** 6
            if form == q5:
                assert peak == ref, (h, peak)
            else:
                gaussian = peak
        if h >= 16:
            print(f" (5.3) h={h} Gaussian={gaussian} Q5={ref or '-'}")


def spacing():
    gap = Q(1)
    for t in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        pairs = [
            (d, r) for d in range(t, 2 * t) for r in range(d) if (r * r + 1) % d == 0
        ]
        for q in range(1, 21):
            pts = sorted(
                Q(r * pow(q, -1, d) % d, d) for d, r in pairs if gcd(q, d) == 1
            )
            if pts:
                delta = min(y - x for x, y in zip(pts, pts[1:] + [1 + pts[0]]))
                gap = min(gap, q * t * delta)
    assert Q(1, 4) < gap < 1
    print(f" Closed arc max=1 <= 25, minimum scaled gap={gap}")
    d, c = 1, 0
    for j in range(3):
        d, c = 469 * d + 1080 * c, 829 * c + 360 * d
        assert d * d + d * c - 3 * c * c == 1
        a = pow(d, -1, c)
        b = (a * d - 1) // c
        u, v = d * d + 3 * c * c, (c + d) ** 2 + 3 * c * c
        r, s = b * d + 3 * a * c, (a + b) * (c + d) + 3 * a * c
        assert (r * r + 3) % u == (s * s + 3) % v == 0 and s * u - r * v == 1
        assert u < v < 2 * u and gcd(u * v, 6) == 1
        if j == 0:
            assert (r % u, u, s % v, v) == (184318, 608761, 325799, 1076041)
            print(
                f" D=3 Pell pair {r % u}/{u}, {s % v}/{v}. Split the dyadic interval."
            )


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** i * x * det([r[:i] + r[i + 1 :] for r in rows[1:]])
        for i, x in enumerate(rows[0])
        if x
    )


def geometry():
    for r in (32, 64, 128, 256):
        rows = [(1, j, j * j, Q(1, r + j), Q(j, r + j)) for j in range(5)]
        assert det(rows) == Q(0)
        assert det([(1, j, y) for _, j, _, y, _ in rows[:3]]) == Q(
            2, r * (r + 1) * (r + 2)
        )
    for u in (12, 30, 60, 120, 210, 360, 420, 840, 1001, 2310, 2520, 7560, 15120):
        for x, y in ((1, 1), (1, 7), (5, 11), (13, 19)):
            for four in combinations((x, y, x + y, x + 2 * y, x + 3 * y), 4):
                ms = sorted((Q(a, u).denominator for a in four), reverse=True)
                assert prod(ms) % (u // gcd(u, 6)) ** 3 == 0
                assert u**3 <= (6 * ms[1]) ** 3 * ms[0]
    for m in range(3, 31):
        rows = [(1, m, m * m + 1), (1, m + 1, m * m + m + 1), (1, m, m * m + 2)]
        assert abs(det(rows)) == 1
        pts = [(Q(x, u), Q(y, u)) for x, y, u in rows]
        # Four times the squared enclosing radius is at least the squared diameter.
        diam2 = max(norm(x - a, y - b) for (x, y), (a, b) in combinations(pts, 2))
        assert diam2 * max(u for _, _, u in rows) ** 3 > 1
    print(" G3 determinants, four denominators and 28 sharp triangles OK")


def fourier(p, pts):
    z = roots(p)
    # Central symmetry cancels all imaginary parts.
    assert all((-x % p, -y % p) in pts for x, y in pts)
    peak = max(
        abs(sum(z[(a * x + b * y) % p][0] for x, y in pts))
        for a, b in product(range(p), repeat=2)
        if a or b
    )
    assert peak**2 <= 4 * p
    return peak / D(p).sqrt()


def power(rows, p):
    # Integer matvecs for p^2(K-J), rescaled between iterations.
    cols = [[] for _ in rows]
    for i, row in enumerate(rows):
        for j in row:
            cols[j].append(i)

    def apply(matrix, v):
        total = sum(v)
        return [p * sum(map(v.__getitem__, row)) - total for row in matrix]

    v = [((i + 7) ** 5 % 10007) - 5003 for i in range(p * p)]
    for _ in range(110):
        w = apply(cols, v)
        u = apply(rows, w)
        scale = max(map(abs, u))
        v = [(t << 64) // scale for t in u]
    w = apply(cols, v)
    return (D(sum(t * t for t in w)) / sum(t * t for t in v)).sqrt() / (p * p)


def operator():
    print(" p  a  power estimate  sqrt(p)*estimate  E1/p^1.5  G1/sqrt(p)")
    for p in (5, 7, 11, 13, 17, 29):
        pts = list(product(range(p), repeat=2))
        ns = [norm(*z) % p for z in pts]
        units = [i for i, n in enumerate(ns) if n]
        circles = [[z for z, n in zip(pts, ns) if n == t] for t in range(p)]
        g1 = fourier(p, circles[1])
        chars = [chi(i, p) for i in range(p)]
        for a in (1, chars.index(-1)):
            radii = [a * pow(n, -1, p) % p if n else 0 for n in ns]
            rows = [
                {(x + u) % p * p + (y + v) % p for u, v in circles[r]} if r else set()
                for (x, y), r in zip(pts, radii)
            ]
            # Two bitsets per row encode the signed discriminant matrix.
            masks = []
            peak = 0
            for i in units:
                x, y = pts[i]
                b = radii[i]
                pos = neg = 0
                for j in units:
                    u, v = pts[j]
                    c = radii[j]
                    d = norm(x - u, y - v) % p
                    count = len(rows[i] & rows[j])
                    if not d:
                        assert count == (p - chars[-1] if i == j else int(b != c))
                        continue
                    sign = chars[(4 * b * c - (d - b - c) ** 2) % p]
                    assert count == 1 + sign
                    if sign > 0:
                        pos |= 1 << j
                    elif sign < 0:
                        neg |= 1 << j
                for j, (plus, minus) in zip(units, masks):
                    u, v = pts[j]
                    if norm(x - u, y - v) % p:
                        corr = ((pos & plus) | (neg & minus)).bit_count() - (
                            (pos & minus) | (neg & plus)
                        ).bit_count()
                        peak = max(peak, abs(corr))
                masks.append((pos, neg))
            assert peak**2 <= 9 * p**3
            op = power(rows, p)
            scaled = op * D(p).sqrt()
            assert 1 < scaled < D("2.5") and op**8 * p < 1
            print(
                f" {p:2} {a:2} {op:14.6f} {scaled:17.6f} {peak / D(p**3).sqrt():9.5f} {g1:11.5f}"
            )


def lp():
    def certify(rows, rhs, x, dual):
        assert min(x) >= 0 and min(dual) >= 0
        assert all(sum(a * b for a, b in zip(row, x)) <= c for row, c in zip(rows, rhs))
        assert [sum(a * b for a, b in zip(col, dual)) for col in zip(*rows)] == [1] + [
            0
        ] * (len(x) - 1)
        assert sum(a * b for a, b in zip(rhs, dual)) == x[0]

    certify(
        [(3, 1, 1), (1, -1, 0), (4, -1, 0), (8, 0, 0), (0, 0, -1)],
        [1, Q(-1, 2), 0, 1, 0],
        [Q(1, 8), Q(5, 8), 0],
        [Q(1, 4), Q(1, 4), 0, 0, Q(1, 4)],
    )
    rows = [(1, -1, 0, -1), (3, 1, 1, 0), (1, 0, 0, -1), (Q(3, 2), 0, 0, 1)]
    rhs = [Q(-1, 2), 1, Q(1, 8), Q(1, 4)]
    # Include beta >= 0 in the dual.
    certify(
        rows + [(0, 0, -1, 0)],
        rhs + [0],
        [Q(3, 22), Q(13, 22), 0, Q(1, 22)],
        [Q(2, 11), Q(2, 11), 0, Q(2, 11), Q(2, 11)],
    )
    x = (Q(13, 100), Q(59, 100), Q(1, 100), Q(1, 20))
    assert x[0] > Q(1, 8) and all(
        sum(a * b for a, b in zip(row, x)) < c for row, c in zip(rows, rhs)
    )
    print(" LP suprema A=1/8 B=3/22 sigma=1/22. Strict witness theta=13/100.")


def sieve_dde():
    zero, one, h = D(0), D(1), D("0.5")
    N_deg = 96
    P_deg = 144

    def val_poly(p, x):
        b = zero
        for a in reversed(p):
            b = b * x + a
        return b

    def step_dde(p, k):
        q = [zero]
        a = zero
        for i in range(N_deg):
            a = (p[i] - a) / (k - h)
            q.append(a / (i + 1))
        return q

    J_seg = {1: [one] + [zero] * N_deg}
    j_seg = {1: [zero] * (N_deg + 1)}
    for k in range(2, 10):
        for X_s, Y_s in [(J_seg, j_seg), (j_seg, J_seg)]:
            X_s[k] = step_dde(Y_s[k - 1], k)
            X_s[k][0] = val_poly(X_s[k - 1], h) - val_poly(X_s[k], -h)

    def get_dde(X_s, t):
        return val_poly(X_s[int(t)], t - int(t) - h)

    @lru_cache(None)
    def richert_data(v):
        b, c = v.ln(), one / v
        for k in range(3, int(v - one) + 1):
            d = v - k - h
            end = min(h, d - one)
            if end <= -h:
                continue
            a = [d.ln()] + [-one / (i * (2 * d) ** i) for i in range(1, P_deg + 1)]
            t = [one / d / (2 * d) ** i for i in range(P_deg + 1)]
            R = [
                ((2 * end) ** i - (-one) ** i) / i for i in range(1, N_deg + P_deg + 1)
            ]
            for i in range(N_deg):
                u = (i + 1) * J_seg[k][i + 1] * h ** (i + 1)
                b += u * sum(a[w] * R[i + w] for w in range(P_deg + 1))
                c += u * sum(t[w] * R[i + w] for w in range(P_deg + 1))
        return get_dde(j_seg, v), get_dde(J_seg, v - one) / (v - one), b, c

    def cut_fn(m, v):
        b, d, A, B = richert_data(v)
        a = m - 1
        t = (-a * b).exp()
        U = A + (1 - t / v).ln()
        return U / b - 1, B + t / (v - t) * (one / v + a * d) - d * U / b, v / (v - t)

    def test_C_fn(m, v, C_val):
        b, d, A, B = richert_data(v)
        a = m - 1
        t = (C_val / 2 - a * b).exp()
        return (
            2 * b - C_val / m - A - (1 - t / v).ln(),
            2 * d - B - t / (v - t) * (one / v + a * d),
            v / (v - t),
        )

    gamma_dec = D("0.57721566490153286060651209008240243104215933593992")
    K_dec = 2 * gamma_dec.exp()

    richert_rows = [
        (
            8,
            "5.231117419",
            "0.178248133",
            "8.440437969",
            "12.125644767",
            6,
            102,
            "6.3848",
            "5.27",
        ),
    ]
    eps = D("1e-8")
    for m, v0, del0, w0, C0, r_gs, a_W, R_ub_s, M_lb_s in richert_rows:
        v, delta, w, C_v = map(D, (v0, del0, w0, C0))
        assert cut_fn(m, v - eps)[1] < -D("1e-10") and cut_fn(m, v + eps)[1] > D(
            "1e-10"
        )
        assert abs(cut_fn(m, v)[0] - delta) < D("1e-9")
        assert test_C_fn(m, w, C_v - eps)[0] > D("5e-10")
        U_c, V_c, _ = test_C_fn(m, w, C_v + eps)
        assert U_c + D("0.001") * abs(V_c) < -D("5e-10")
        theta = one / m
        Z = theta / 7
        W = D(a_W) / 1000
        Y = D("0.3")
        b_p = h - 2 * Z
        l_p = (theta - W) / Z
        T_sum = zero
        for i in range(512):
            u_i = l_p + (6 - l_p) * i / 512
            v_i = l_p + (6 - l_p) * (i + 1) / 512
            B_i = one if v_i <= 3 else get_dde(J_seg, v_i)
            T_sum += B_i * (
                ((7 - u_i) / (7 - v_i)).ln() + (1 - theta / Y) * (v_i / u_i).ln()
            )
        U_int = (Y / W).ln() / b_p + (1 / b_p - 1 / Y) * ((b_p - W) / (b_p - Y)).ln()
        j7 = get_dde(j_seg, D(7))
        R_val = 1 / Y + (T_sum + 7 * U_int / K_dec) / j7
        M_val = 2 * m * j7 * (r_gs + 1 - R_val) / (r_gs + 1 - 1 / Y)
        assert R_val < D(R_ub_s) - D("1e-6")
        assert M_val > D(M_lb_s) + D("1e-5")
        assert 2 * m == 16 and 0 < delta < 1 and m + 1 == 9
        assert f"{M_val:.4f}" == "5.2754"
        print(f" C1 P_16 -> P_9 delta={cut_fn(m, v)[0]:.9f} C8={C_v} +/- 1e-8")
        print(f"    P_6 R={R_val:.9f} < 6.3848, counting={M_val:.9f} > 5.27")


def subgroup():
    assert 16 * (16 - 1) + 1 == 241

    def D_atanh(y: Q) -> Q:
        u = (y - 1) / (y + 1)
        u2 = u * u
        term = u
        acc = Q(0)
        for j in range(22):
            acc += term / (2 * j + 1)
            term *= u2
        return 2 * acc

    # On [1,2], the omitted tail is bounded by a geometric series.
    # Every argument below lies in [1,64], with at most six binary shifts.
    err = 7 * 2 * Q(1, 3) ** 45 / (45 * (1 - Q(1, 9)))
    D2_rat = D_atanh(Q(2))

    def log_rat(t: Q) -> Q:
        assert 1 <= t <= 64
        b = 0
        y = t
        while y >= 2:
            y /= 2
            b += 1
        while y < 1:
            y *= 2
            b -= 1
        return b * D2_rat + D_atanh(y)

    tiered_cases = [
        (8, 17, Q(91, 1), 139719427, 140),
        (8, 28, Q(561, 10), 84760079, 85),
    ]
    for N_par, V_par, A_par, exp_int, exp_S in tiered_cases:
        num = Q(0)
        uncertainty = Q(0)
        for m in range(N_par - 1, V_par - 1):
            a_m = Q(1, m + 2)
            b_m = min(Q(1, m + 1), Q(m, 1) / A_par)
            if b_m <= a_m:
                continue
            term1 = m * log_rat(b_m / a_m)
            term2 = (m - A_par / N_par) * log_rat((1 - N_par * a_m) / (1 - N_par * b_m))
            num += term1 + term2
            uncertainty += (m + abs(m - A_par / N_par)) * err
        den = log_rat(Q(V_par, N_par) - 1)
        B_val = A_par + num / den
        scaled = int((B_val * 10**6).numerator // (B_val * 10**6).denominator)
        assert scaled == exp_int, (
            f"Exact rational mismatch for N={N_par}, V={V_par}: got {scaled} vs {exp_int}"
        )
        assert num > uncertainty and den > 0
        lower = A_par + (num - uncertainty) / (den + err)
        upper = A_par + (num + uncertainty) / den
        assert scaled == lower * 10**6 // 1 == upper * 10**6 // 1 and upper < exp_S
    richert_cands_8 = []
    for V in range(17, 25):
        s = Q(V, 8)
        C_8 = 8 + log_rat(s - (s - 1) ** (-7)) / log_rat(s - 1)
        r_v = int(C_8.numerator // C_8.denominator)
        den = log_rat(s - 1)
        num = log_rat(s - (s - 1) ** (-7))
        assert r_v <= 8 + num / (den + err) <= 8 + (num + err) / den < r_v + 1
        k_v = V - 1
        S_v = 1 + (k_v - 1) * r_v
        richert_cands_8.append(S_v)
    assert richert_cands_8 == [181, 177, 171, 181, 172, 181, 190, 199], (
        f"Richert N=8 mismatch: {richert_cands_8}"
    )
    print(" C5 subgroup bounds 241, 171, 140, 85")


def constants():
    sieve_dde()
    half = D("0.5")
    cg = half - D(3) / 8 * (-D(7) / 8).exp()
    ha = D(2) / 3 * D("2.5").ln()
    cab = half - ((ha - D(7) / 8) / 2).exp() / 4
    assert abs(cg - D("0.3436767426")) < D("1e-9")
    assert abs(cab - D("0.280930033")) < D("1e-9")
    print(f" C2 Gaussian={cg:.12f} Type I + fixed-ell={cab:.12f}")
    ub = 2 * (D("1.125") + D(24).ln())
    rho = (D(3) / 23 - D(1) / 8) * (1 - D(2) / 19 * (1 + D("1.4").ln()))
    lo, hi = D("0.25") + 2 * rho, ub - D(10) / 3 * rho
    assert D("8.60610") < ub < D("8.60611")
    assert lo > D("0.25934") and hi < D("8.591")
    print(f" C3 [0.25, {ub:.10f}] factorable 3/23 [{lo:.10f}, {hi:.10f}]")
    for p in (5, 7, 13, 17):
        pts = [(x, y) for x, y in product(range(p), repeat=2) if norm(x, y) % p == 1]
        print(f"    Weil-Salie d={p} max/sqrt(d)={fourier(p, pts):.7f}")
    for a in (-1, 1, 2, -2):
        for r in (3, 5, 7, 11, 13):
            g = density(1, r, -a)
            finite = sum(density(1, r**j, -a) for j in range(2, 9))
            assert finite + density(1, r**8, -a) / (r - 1) == g / (r - 1)
        assert sum(density(1, 2**j, -a) for j in range(2, 9)) + density(
            1, 256, -a
        ) == 2 * int(a % 4 == 3)
    print(" C4 multiplicity excess: exact local geometric tails OK")
    subgroup()


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((limit - p * p) // p + 1)
    powers = {}
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            n = p * p
            while n <= limit:
                powers[n] = p
                n *= p
    assert sum(prime[: X + 1]) == 295947
    return prime, powers


def slope(d, primes):
    # Wave 10A and 10B use different cutoffs for the accelerated product.
    limit = 50000 if d == 1 else 200000
    scale = {1: 4, 2: 8, 3: 12, 5: 5}[d]
    psi = D(scale).sqrt() / PI if d != 1 else D(4) / PI
    if d != 1:
        psi *= D(d) / (d - 1)
    for p in primes:
        if p > limit:
            break
        if d % p:
            c = chi(-d, p)
            psi *= 1 - D(c) / ((p - 1) * (p - c))
    return PI * psi / (2 * D(d).sqrt())


# Range reduction to a table node followed by the atanh series.
# The residual argument is < 1/512. Keep 70 decimal places internally.
SCALE = 10**70
LOG_TABLE = [int((D(i) / 256).ln() * SCALE) for i in range(256, 513)]


@lru_cache(None)
def log_int(n):
    k = n.bit_length() - 1
    i = (n * 256) >> k
    node = i << k
    t = (256 * n - node) * SCALE // (256 * n + node)
    t2 = t * t // SCALE
    total = 0
    for j in range(1, 26, 2):
        total += t // j
        t = t * t2 // SCALE
    return k * LOG_TABLE[-1] + LOG_TABLE[i - 256] + 2 * total


def weighted(d, prime, powers):
    weights = defaultdict(int)
    pairs = Counter()
    fi = Counter()
    for ell in range(2, isqrt(X) + 1):
        r = ell if prime[ell] else powers.get(ell)
        if not r:
            continue
        ll = ell * ell
        for m in range(isqrt((X - ll) // d) + 1):
            n = ll + d * m * m
            p = n if prime[n] else powers.get(n)
            if p:
                mult = 2 if m else 1
                weights[n] += mult * log_int(r) * log_int(p)
                pairs[n] += mult
                if d == 1 and r == ell and p == n:
                    fi[n] += 1
    return sorted(weights.items()), pairs, fi


def audit(items, d, x, rate):
    # Between jumps the discrepancy is affine. Only the updated residue
    # needs evaluation at each jump. The right endpoint covers all tails.
    qu, qf = (6, 7) if x == SMALL else (7, 8)
    main = int(rate * SCALE**2)
    total = sum(w for n, w in items if n <= x)
    ratio = D(total) / (x * main)
    assert abs(ratio - 1) < D("0.04")
    uniform = fixed = mesh_u = mesh_f = endpoint = 0
    for q in range(1, qf + 1):
        units = [a for a in range(q) if gcd(a, q) == 1]
        rates = [density(d, q, a) for a in range(q)]
        assert sum(rates) == 1
        slopes = [main * r.numerator // r.denominator for r in rates]
        sums = [0] * q
        sup = [0] * q
        mesh = [0] * q
        step = x // 32
        y = step

        def sample(y):
            for a in units:
                mesh[a] = max(mesh[a], abs(sums[a] - y * slopes[a]))

        for n, w in items:
            if n > x:
                break
            while y < n:
                sample(y)
                y += step
            a = n % q
            before = sums[a] - n * slopes[a]
            sup[a] = max(sup[a], -before, before + w)
            sums[a] += w
        while y <= x:
            sample(y)
            y += step
        assert sum(sums) == total
        ends = [abs(sums[a] - x * slopes[a]) for a in units]
        for a, end in zip(units, ends):
            sup[a] = max(sup[a], end)
            assert mesh[a] <= sup[a]
        if q <= 6:
            endpoint += max(ends)
        if q <= qu:
            uniform += max(sup[a] for a in units)
            mesh_u += max(mesh)
        fixed += sup[1 % q]
        mesh_f += mesh[1 % q]
    u, f, mu, mf, end = [
        D(v) / (x * main) for v in (uniform, fixed, mesh_u, mesh_f, endpoint)
    ]
    assert 0 < mu <= u < 1 and 0 < mf <= f < 1
    print(
        f" D={d} X=2^{x.bit_length() - 1} T/main={ratio:.6f} sup Q={qu}: {u:.8f} "
        f"a=1 Q={qf}: {f:.8f} endpoint Q=6: {end:.5f}"
    )
    if d == 1:
        row = f"{ratio:.6f} {mu:.5f} {mf:.5f}"
        assert row == (
            "0.996270 0.03502 0.02764" if x == SMALL else "0.995116 0.03910 0.03012"
        ), row
        print("    Wave 10A 32-point mesh (T/main, uniform, fixed)", row)
    elif x == X:
        assert f"{end:.5f}" == {2: "0.04204", 3: "0.04630", 5: "0.02940"}[d]


def live(prime, powers, primes):
    for n in (2, 3, 127, 1025, X - 1):
        assert abs(D(log_int(n)) / SCALE - D(n).ln()) < D("1e-58")
    for d in (1, 2, 3, 5):
        items, pairs, fi = weighted(d, prime, powers)
        rate = slope(d, primes)
        if d != 1:
            assert sum(pairs.values()) == {2: 80830, 3: 77398, 5: 24422}[d]
        for x in (SMALL, X):
            audit(items, d, x, rate)
            if d == 1:
                population = sorted(p for p in fi if p <= x)
                overlap = {
                    4 + t * t
                    for t in range(3, isqrt(x - 4) + 1, 2)
                    if prime[t] and prime[4 + t * t]
                }
                assert {p for p in population if fi[p] == 2} == overlap
                uq = sum(fi[p] for p in population)
                assert uq == len(population) + len(overlap)
                assert (len(population), len(overlap)) == (
                    (15405, 42) if x == SMALL else (49813, 58)
                )
                print(
                    f"    pi_FI + overlap = {len(population)} + {len(overlap)} = {uq}"
                )
    log_int.cache_clear()
    return population


def factor_table():
    # Store only a smallest divisor for composites. Zero denotes a prime or 1.
    from array import array

    spf = array("H", [0]) * (X + 5)
    for p in range(2, isqrt(X + 4) + 1):
        if not spf[p]:
            for n in range(p * p, X + 5, p):
                if not spf[n]:
                    spf[n] = p

    def factor(n):
        fs = []
        while n > 1:
            p = spf[n] or n
            fs.append(p)
            n //= p
        return tuple(fs)

    return factor


def almost(fi, factor):
    cases = [
        ("p+2", (p + 2 for p in fi), (5447, 19375, 49230, 49798, 38745)),
        ("p-2, p>5", (p - 2 for p in fi if p > 5), (2939, 13261, 48742, 49791, 34396)),
        ("X-p", (X - p for p in fi), (7149, 23328, 49416, 49803, 40375)),
        ("X+2-p", (X + 2 - p for p in fi), (10679, 31304, 49795, 49813, 45566)),
        (
            "(p-1)/4, p=5 mod 8",
            ((p - 1) // 4 for p in fi if p % 8 == 5),
            (4128, 12837, 24950, 25107, 20608),
        ),
    ]
    print(" C1 sequence             P1    P2    P6    P9  sqf rough P6  fraction")
    assert 1 < X < 2**56
    for name, seq, ref in cases:
        hist = Counter()
        rough = 0
        for n in seq:
            fs = factor(n)
            assert prod(fs) == n
            hist[len(fs)] += 1
            # P^-(1) = infinity. Every prime exceeds X^(1/56).
            rough += len(fs) <= 6 and len(set(fs)) == len(fs)
        counts = (
            hist[1],
            *(sum(hist[i] for i in range(k + 1)) for k in (2, 6, 9)),
            rough,
        )
        assert counts == ref, (name, counts)
        print(
            f"    {name:19}",
            *(f"{c:5}" for c in counts),
            f"{D(rough) / sum(hist.values()):13.6f}",
        )


def kubilius(a, fi, qs, cap):
    # Joint law of valuations capped at cap, including the terminal tail.
    model = {(): Q(1)}
    for q in qs:
        tail = [Q(1)] + [density(1, q**j, -a) for j in range(1, cap + 1)] + [Q(0)]
        model = {
            key + (j,): v * (tail[j] - tail[j + 1])
            for key, v in model.items()
            for j in range(cap + 1)
        }
    assert sum(model.values()) == 1 and min(model.values()) >= 0
    obs = Counter(
        tuple(sum((p + a) % q**j == 0 for j in range(1, cap + 1)) for q in qs)
        for p in fi
    )
    tv = sum(abs(Q(obs[k], len(fi)) - v) for k, v in model.items()) / 2
    assert 0 < tv < Q(1, 10)
    return dec(tv)


def shifted(fi, factor, primes):
    kappa = slope(1, primes)

    # For each possible largest factor near the cutoff, cache the exact
    # comparison threshold. The uniform cutoff 256 handles larger factors.
    @lru_cache(None)
    def threshold(r):
        lo, hi = 0, X + 1
        power_r = r**10000
        while hi - lo > 1:
            m = (lo + hi) // 2
            if m**3437 < power_r:
                lo = m
            else:
                hi = m
        return lo

    assert 256**10000 > X**3437
    print(" C2-C4 Euler products and excess sums truncated at 200000")
    for a in (-1, 1, 2, -2, 4):
        da = D("0.5") if a % 2 == 0 else D(1 if a % 4 == 1 else 2)
        excess = D(2 if a % 4 == 3 else 0)
        for r in primes:
            g = dec(R_D_pe_formula(1, r, 1, -a))
            da *= 1 - D(1) / r + g
            excess += g / (r - 1)
        omega = big = large = early = total = 0
        for p in fi:
            fs = factor(p + a)
            f = Counter(fs)
            tau = prod(e + 1 for e in f.values())
            total += tau
            if p <= SMALL:
                early += tau
            omega += len(f)
            big += len(fs)
            if a != 4:
                large += fs[-1] >= 256 or p <= threshold(fs[-1])
        ratios = [
            v * D(x).ln() / (kappa * da * x) for v, x in ((early, SMALL), (total, X))
        ]
        assert 1 < ratios[1] < ratios[0] < D("8.607")
        print(f" p{a:+} C3 T={total} ratios={ratios[0]:.6f} -> {ratios[1]:.6f}")
        if a != 4:
            size = D(len(fi))
            diff = (big - omega) / size
            assert abs(diff - excess) < D("0.06") and D("0.9") < large / size < 1
            tv = kubilius(a, fi, (2, 3, 5, 7, 11, 13), 1)
            tv2 = kubilius(a, fi, (2, 3, 5, 7), 3)
            print(f"    C2 P+ > p^0.3437: {large}/{len(fi)} = {large / size:.6f}")
            print(
                f"    C4 omega={omega / size:.5f} Omega={big / size:.5f} excess={diff:.5f} "
                f"model={excess:.5f} TV(q<=13)={tv:.5f} TV(q<=7, cap=3)={tv2:.5f}"
            )


def artin(fi, factor, primes):
    bases = (2, 3, 5, 6, 7, 10, 4, 9)
    counts = Counter()
    rough = hits = 0
    for p in fi:
        fs = factor(p - 1)
        exps = [(p - 1) // r for r in sorted(set(fs))]
        eligible = (
            p % 8 == 5
            and len(fs) - 2 <= 6
            and len(set(fs[2:])) == len(fs) - 2
            and min(fs[2:], default=301) > 300
        )
        rough += eligible
        for b in bases:
            if b % p and all(pow(b, e, p) != 1 for e in exps):
                counts[b] += 1
                hits += b == 2 and eligible
    common = prod(1 - dec(R_D_pe_formula(1, r, 1, 1)) / r for r in primes)
    print(" C5 base  primitive  empirical  conjectural (odd primes <= 200000)")
    for b in bases:
        observed = D(counts[b]) / len(fi)
        if b in (4, 9):
            predicted = D(0)
            assert counts[b] == 0
        else:
            if b % 2 == 0:
                predicted = common / 2
            else:
                nonres = sum(density(1, b, a) for a in range(1, b) if chi(a, b) == -1)
                predicted = common * dec(nonres / (1 - density(1, b, 1) / b))
            assert abs(observed - predicted) < D("0.01"), (b, observed, predicted)
        print(f"    {b:4} {counts[b]:10} {observed:10.6f} {predicted:12.6f}")
    assert 1000 * hits > 999 * rough
    print(
        f"    b=2 squarefree P6, p=5 mod 8, P- > 300: {hits}/{rough} = {D(hits) / rough:.7f}"
    )


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="ascii", newline="\n")
    print("Tool 12 | Fouvry-Iwaniec, Bombieri-Vinogradov and Artin")
    factorizations()
    section(2, "Line averaging, conic moments and spacing")
    lines()
    local()
    spacing()
    section(3, "Lemma G and Route 5")
    geometry()
    operator()
    lp()
    section(4, "Corollary certificates")
    constants()
    section(5, "Weighted BV and distinct FI primes")
    prime, powers = sieve(X + 4)
    primes = [r for r in range(3, 200001, 2) if prime[r]]
    fi = live(prime, powers, primes)
    section(6, "Live corollaries at X=2^22")
    factor = factor_table()
    almost(fi, factor)
    shifted(fi, factor, primes)
    artin(fi, factor, primes)
    print("\nALL 6 VERIFICATION MODULES PASSED (100% DETERMINISTIC)")


if __name__ == "__main__":
    main()
