"""Exact integral q-expansions. Normalize a(n) as a(n)*sqrt(n)/n^((k)/2)."""
from decimal import Decimal as D, getcontext
from hashlib import sha256
from math import comb, gcd, isqrt
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Disable optimization.")

# Fixed decimal input and round-to-nearest arithmetic, no platform libm.
pi = D("3.14159265358979323846264338327950288419716939937510582097")

getcontext().prec = 55
X = 50000
M = X + 2


def log(x):
    return D(x).ln()


def finite_identities():
    """Small exhaustive checks separate from the modular-form data."""
    marks = (5, 7, 11, 13)
    pairs = 0
    for h in (-61, -2, 1, 47):
        for p in marks:
            for q in marks:
                if p == q:
                    continue
                lhs = {(p*m-h, q*m-h) for m in range(1, 201)
                       if 1 <= p*m-h <= 120 and 1 <= q*m-h <= 120}
                rhs = {(u, v) for u in range(1, 121) for v in range(1, 121)
                       if u+h > 0 and v+h > 0 and q*u-p*v == (p-q)*h}
                assert lhs == rhs
                pairs += len(lhs)
    # Check the progression period even when the target is not a unit.
    for ell in range(1, 17):
        for r in range(1, 31):
            for b in range(ell):
                sol = [v for v in range(ell) if r*v % ell == b]
                d = gcd(ell, r)
                assert len(sol) == (0 if b % d else d)
                if sol:
                    assert sol == list(range(sol[0], ell, ell//d))
    for r in range(1, 61, 3):
        assert (r*1-2) % 3 == 2
    # Truncated Omega generating polynomial. At a prime power a
    # finite difference telescopes. Check the full divisor convolution.
    for n in range(1, 401):
        for z in (-1, 0, 2):
            def values(d):
                b, exponent = 1, 0
                while d > 1:
                    p = spf[d]
                    j = 0
                    while d % p == 0:
                        d //= p
                        j += 1
                    if p <= 7:
                        exponent += j
                        b *= (z-1)*z**(j-1)
                    else:
                        b = 0
                return b, exponent
            assert sum(values(d)[0] for d in range(1, n+1)
                       if n % d == 0) == z**values(n)[1]
    # The alternating truncation through J-1 is exact for 0 < r < J.
    for r in range(16):
        for j in range(1, 9):
            approx = sum((-1)**i*comb(r, i) for i in range(j))
            assert abs(approx - int(r == 0)) <= comb(r, j)
    print("Shifted pairs", pairs, "AP periods, CM mod 3, truncated Omega, Bonferroni PASS")


def eta_power(limit, jacobi):
    # F = E^24 = (E^3)^8, E = product (1-q^j). Use B F' = k B' F.
    if jacobi:
        terms = [(i*(i+1)//2, (-1)**i*(2*i+1)) for i in range(1, isqrt(2*limit)+1)]
        k = 8
    else:
        terms = sorted((i*(3*i+s)//2, (-1)**i) for i in range(1, isqrt(limit)+1)
                       for s in (-1, 1))
        k = 24
    f = [1]
    for n in range(1, limit+1):
        acc = 0
        for j, b in terms:
            if j > n:
                break
            acc += ((k+1)*j-n)*b*f[n-j]
        a, rem = divmod(acc, n)
        assert not rem
        f.append(a)
    return [0] + f


def cm_eta(limit):
    # eta(4z)^2 eta(8z)^2
    a = [0]*(limit+1)
    a[1] = 1
    for step in (4, 4, 8, 8):
        out = a.copy()
        for i in range(1, isqrt(limit//step)+1):
            for j in (step*i*(3*i-1)//2, step*i*(3*i+1)//2):
                sign = (-1)**i
                for t in range(1, limit-j+1, 4):
                    out[t+j] += sign*a[t]
        a = out
    return a


def cm_prime(p):
    if p == 2 or p % 4 == 3:
        return 0
    for b in range(2, isqrt(p)+1, 2):
        a = isqrt(p-b*b)
        if a*a + b*b == p:
            return 2*a if (a+b) % 4 == 1 else -2*a
    raise AssertionError(p)


spf = list(range(M+1))
divs = [0]*(M+1)
for i in range(1, M+1):
    for j in range(i, M+1, i):
        divs[j] += 1
        if i > 1 and spf[j] == j:
            spf[j] = i
primes = [i for i in range(2, M+1) if spf[i] == i]
mu, li = [0, 1], [0, 1]
for n in range(2, M+1):
    p = spf[n]
    li.append(-li[n//p])
    mu.append(0 if (n//p) % p == 0 else -mu[n//p])

finite_identities()
tau = eta_power(M-1, False)
assert tau == eta_power(M-1, True)
cm = cm_eta(M)
assert all(cm[p] == cm_prime(p) for p in primes)
assert all(v == 0 or n % 4 == 1 for n, v in enumerate(cm))
print("Exact checks through", M, "including shift padding")
print("Delta: pentagonal vs Jacobi. CM: eta product vs primary Gaussian primes.")
for name, a, k, level, density in (("Delta", tau, 12, 1, 8/(3*pi)),
                                  ("CM32", cm, 2, 32, 2/pi)):
    assert a[1] == 1
    count = 0
    for p in primes:
        for r in range(1, M//p+1):
            correction = p**(k-1)*a[r//p] if level % p and r % p == 0 else 0
            assert a[p*r] == a[p]*a[r] - correction
            count += 1
    assert all(a[n]**2 <= divs[n]**2*n**(k-1) for n in range(1, M+1))
    assert count == 129960
    if level == 32:
        assert all(a[n]*(0, 1, 0, -1)[n % 4] == a[n] for n in range(1, M+1))
        assert all(a[p*p] == -p for p in primes if p % 4 == 3 and p*p <= M)
    print(name, "Hecke checks", count, "Deligne envelope PASS")
    print("sha256 comma-separated a(1)..a(50000)",
          sha256(",".join(map(str, a[1:X+1])).encode()).hexdigest())
    print("a(1)..a(12)", a[1:13], "a(50000)", a[X])
    v = [D(0)] + [D(a[n])*D(n).sqrt()/n**(k//2) for n in range(1, M+1)]
    print(f"theory prime mean {density:.12f}  abs exponent {density-1:.12f}  "
          f"A exponent {density-2:.12f}  Hughes7 error exponent {density/2-1:.12f}")
    for x in (1000, 5000, 10000, 25000, X):
        I = range(1, x+1)
        P = [p for p in primes if p <= x and level % p]
        mass = sum(abs(v[n]) for n in I)
        scale = x*log(x)**(density-1)
        sq = sum(D(a[n]**2)/n**(k-1) for n in I)
        d2 = sum(divs[n]**2 for n in I)
        print(f"x={x} good_primes={len(P)} abs={mass:.10f} scale={scale:.10f} "
              f"ratio={mass/scale:.10f} sq/x={sq/x:.10f} d2sq={d2} "
              f"d2sq/(xL^3)={d2/(x*log(x)**3):.10f} norm_ratio={(sq/d2).sqrt():.10f}")
        print(" sum lambda(n)*[mu,Liouville,chi4](n+1)",
              *(f"{sum(v[n]*fn(n+1) for n in I):.10f}"
                for fn in (mu.__getitem__, li.__getitem__, lambda m: (0,1,0,-1)[m%4])))
        print(" sum log(p)*[lambda,abs(lambda)](p+2) all primes",
              *(f"{sum(D(p).ln()*fn(v[p+2]) for p in primes if p<=x):.10f}"
                for fn in (lambda t: t, abs)))
        sums = [D(0)]*4
        for p in P:
            u, w = 1, a[p]
            for m in range(1, 5):
                val = D(w)/D(p**((k-1)*m)).sqrt()
                if p**m <= M:
                    assert w == a[p**m]
                sums[m-1] += val*mu[p+2]
                u, w = w, a[p]*w-p**(k-1)*u
        print(" sum U_m*mu(p+2), m=1..4", *(f"{s:.10f}" for s in sums))
print("CM32 twist chi4(n) fixes coefficients. U_2 inert = -1.")
print("Theory log exponents: mean squares 0 vs 3, L2 norm ratio -3/2; Hughes5(C=2) 0.")
print("PASS")
