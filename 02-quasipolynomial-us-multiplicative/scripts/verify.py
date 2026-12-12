"""Finite audit. Python standard library only. All verdicts use integer or rational arithmetic."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from math import isqrt, prod
from itertools import product

getcontext().prec = 45


def dec(x):
    return D(x.numerator) / D(x.denominator)


def show(x):
    return format(x, '.10f')


def ledger():
    print("BASE 2. Illustrative exponents only, NOT values of hidden theorem constants.")
    # r = C D^v h; log2 Q <= 21 r D^c; h' = C D^w log2 Q.
    for s, A, v, c, w, C in [(2, 1, 0, 0, 0, 4), (3, 2, 2, 3, 1, 8),
                              (4, 3, 1, 2, 2, 16)]:
        u = 4
        dim = h = u**A
        power = A*(1+(s-1)*(v+c+w))
        for j in range(s-1):
            r = C*dim**v*h
            q = 21*r*dim**c
            assert q.bit_length() < 8*r
            assert 16*r+4 < C*dim**w*q
            # Sample log2(log2 Z) = 64 q. Compare exponents without
            # constructing Z. Include the Bonferroni rounding cost.
            assert 16*r <= 32*q
            assert (200*r).bit_length()+16*r+1 < 64*q-2
            assert (10*q).bit_length() < 64*q
            assert 8*r > r+5 and 20*r >= 16*r+r+4
            h = C*dim**w*q
            print("s", s, "step", j+1, "r", r, "log2Q_budget", q, "h_next", h)
        assert h == (21*C*C)**(s-1)*u**power
        # M_natural >= 1000 h is sufficient for the terminal loss.
        m = 1000*h
        assert 125*h < m//3 and 10*h < m//4
        print("inverse_power", F(1,power), "M_test", m, "T=2^(10h) Halasz_tail=2^(-5h)")
    for r in (4, 8, 16):
        blocks = 2**(16*r)-2**(8*r)
        assert F(1,2**r)-F(2,2**(8*r)) > F(blocks,2**(20*r))
        print("r", r, "dyadic_blocks", blocks, "Mertens_ratio", F(1,2**(8*r)))
    # MR U^1: delta=2^-r, log2 H=2^(2r), log2 X >= log2 H
    for r in (16, 32, 64):
        e = F(2**(2*r), 15*2**r)
        assert e > r
        print("MR r", r, "first_exception_exponent", e,
              "delta^4_for_second_term", F(1,2**r)**4)
    print("Taylor obstruction, s, theta, s(1-theta), active")
    for s in (2,3,4,6):
        for theta in (F(1,3), F(1,2), F(5,8), F(2,3)):
            a = s*(1-theta)
            print(s,theta,a,a >= 2)


def table(n):
    sp = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if sp[p] == p:
            for m in range(p*p,n+1,p):
                if sp[m] == m:
                    sp[m] = p
    return sp, [p for p in range(2,n+1) if sp[p] == p]


def omega_test():
    print("TRAP 1: z=exp(2*pi*i/12), exact 2*sum=(a+b*sqrt3)+i(c+d*sqrt3)")
    units = [(2,0,0,0),(0,1,1,0),(1,0,0,1),(0,0,2,0),(-1,0,0,1),(0,-1,1,0)]
    units += [tuple(-x for x in z) for z in units]
    sp, ps = table(262144)
    om = [0]*len(sp)
    counts = [0]*12
    for n in range(1,len(sp)):
        if n>1:
            om[n] = 1+om[n//sp[n]]
        counts[om[n]%12] += 1
        if n in (256,4096,65536,262144):
            a,b,c,d = [sum(i*j for i,j in zip(counts,col)) for col in zip(*units)]
            assert sum(counts)==n and a*a+3*b*b+c*c+3*d*d>0
            root = D(3).sqrt()
            mean = ((a+b*root)**2+(c+d*root)**2).sqrt()/(2*n)
            dist = (1-root/2)*sum(D(1)/p for p in ps if p<=n//2)
            print(n, (a,b,c,d), "mean_abs",show(mean),"D2_to_1",show(dist),
                  "exp(-D2)",show((-dist).exp()),"not optimized M*")
            if n == 256:
                # |sum z^(Omega(i+h)-Omega(i))|^2 * 4 in Z[sqrt(3)]
                U=V=den=0
                for h in range(n):
                    aa,bb,cc,dd=map(sum,zip(*(units[(om[i+h]-om[i])%12] for i in range(1,n-h+1))))
                    mult = 1 if h==0 else 2
                    U+=mult*(aa*aa+3*bb*bb+cc*cc+3*dd*dd)
                    V+=mult*2*(aa*bb+cc*dd)
                    den+=mult*4*(n-h)**2
                print("U2^4=(U+V sqrt3)/den",U,V,den,"U2",show(((U+V*root)/den).sqrt().sqrt()))
                assert den == 4*(2*n**3+n)//3


def interfaces():
    """Small integer examples of the identities used in B, C and Corollary 6."""
    n = 600
    sp, primes = table(n)
    # Rough cutoff 5. Prime powers above it have a deliberately different law.
    g, b, h = ([0, 1] for _ in range(3))
    for m in range(2, n+1):
        p, rest = sp[m], m
        while rest % p == 0:
            rest //= p
        value = 0 if p <= 5 else (-1 if p % 4 == 3 else 1)
        current = value if m == rest*p else int(p > 5)
        previous = 1 if m == rest*p else (value if m == rest*p*p else int(p > 5))
        g.append(g[rest]*current)
        b.append(b[m//p]*value)
        h.append(h[rest]*(current-value*previous))
        assert sum(b[m//d]*h[d] for d in range(1, m+1) if m % d == 0) == g[m]
    assert all(h[p] == 0 for p in primes) and h[7**3] == 2
    print("ordinary rough convolution through", n, "PASS")

    # Recover the global power coefficients from a translated corner via
    # forward differences in a,b. Hold the two primed variables fixed.
    def phase(t):
        return 19 + 7*t - 3*t*t + 2*t**3

    def corner(a, b):
        return phase(a*b)-phase(4*b)-phase(a*9)+phase(4*9)

    def basis(t, j):
        return F(prod(t-i for i in range(j)), prod(range(1, j+1)))

    def diff(i, j, x, y):
        if i:
            return diff(i-1, j, x+1, y)-diff(i-1, j, x, y)
        if j:
            return diff(i, j-1, x, y+1)-diff(i, j-1, x, y)
        return corner(x, y)

    for a, b0 in product(range(4), repeat=2):
        assert corner(a, b0) == sum(diff(i, j, 11, 23)*basis(a-11, i)*basis(b0-23, j)
                                    for i, j in product(range(4), repeat=2))
    print("translated cubic corner on interpolation grid PASS")

    def local(p, x, d):
        return sum((j+1)*(p*int((x+j*d) % p == 0)-1) for j in range(3))

    # CRT on two full periods, including coincident forms at p=2.
    for degree in range(1, 7):
        actual = sum((local(2, x, d)+local(5, x, d))**degree
                     for x, d in product(range(10), repeat=2))
        model = sum((local(2, x, d)+local(5, y, e))**degree
                    for x, d in product(range(2), repeat=2)
                    for y, e in product(range(5), repeat=2))
        assert actual == model
    print("CRT joint moments through degree 6, primes 2 and 5 PASS")


def zero_band():
    print("TRAP 2: exact avoidance / exponent-one avoidance / repeated / product / Mobius floor check")
    N=100000
    _,ps=table(N)
    for lo,hi in [(2,31),(5,53),(17,43),(317,631),(501,1000)]:
        band=[p for p in ps if lo<=p<=hi]
        count=[0]*(N+1)
        repeated=set()
        for p in band:
            for m in range(p,N+1,p):
                count[m]+=1
                if m%(p*p)==0:
                    repeated.add(m)
        def ie(i,x):
            return x-sum(ie(j+1,x//band[j]) for j in range(i,len(band)) if band[j]<=x)
        avoid=count[1:].count(0)
        assert avoid==ie(0,N)
        restored=0
        for n in repeated:
            ok=True
            for p in band:
                if n%p==0 and n%(p*p)!=0:
                    ok=False
                    break
            restored+=int(ok)
        # f(p)=0 but f(p^a)=1 for a>=2. Check Ramare pointwise off p^2.
        assert len(repeated)<=sum(N//(p*p) for p in band)
        assert all(not count[m] or m in repeated or
                   sum(1 for p in band if m%p==0 and count[m//p]+1==count[m])==count[m]
                   for m in range(1,N+1))
        print(lo,hi,avoid,avoid+restored,len(repeated),show(dec(prod(F(p-1,p) for p in band))),"PASS")


def energy(v):
    # Sum_h (sum_x v_x v_{x+h})^2. Take central coefficient of (V * reverse V)^2.
    # Every coefficient bounded by n^3 max|v|^4. Balanced base extraction is exact.
    n=len(v)
    width=(max(1,2*n**3*max(map(abs,v))**4).bit_length()+7)//8
    digits={x:x.to_bytes(width,'little',signed=True) for x in set(v)}
    mask=2**(8*width)-1
    def pack(seq):
        return int.from_bytes(b''.join(digits[x] for x in seq),'little') - (
            int.from_bytes(b''.join(zero if x>=0 else one for x in seq),'little') << (8*width))
    zero=bytes(width)
    one=(1).to_bytes(width,'little')
    a=pack(v)*pack(v[::-1])
    shift=8*width*(2*n-2)
    return ((a*a + ((1<<shift)//2)) >> shift) & mask


def cubes(v):
    return energy(v),sum((1 if h==0 else 2)*energy([a*b for a,b in zip(v,v[h:])]) for h in range(len(v)))


def brute(v,s):
    n=len(v)
    return sum(prod(v[x+sum(t for j,t in enumerate(h) if i>>j&1)] for i in range(1<<s))
               for h in product(range(1-n,n),repeat=s)
               for x in range(-sum(min(0,t) for t in h),n-sum(max(0,t) for t in h)))


def cutoff():
    print("TRAP 3: interval cubes, f vs f-1 vs f-mean; integer cutoff p^10 <= N")
    for v in ([1,-1,2,0,-3,4],[-7,4,4,-7,4],[1]*7,[0]*3):
        assert cubes(v)==tuple(brute(v,s) for s in (2,3))
    print("signed packing vs direct cube enumeration PASS")
    for n in (64,256,1023,1024,1536):
        sp,ps=table(n)
        f=[0,1]
        for i in range(2,n+1):
            f.append(f[i//sp[i]]*(1 if sp[i]**10<=n else -1))
        f=f[1:]
        m=sum(f)
        assert m%2==n%2
        den=(sum((1 if h==0 else 2)*(n-h)**2 for h in range(n)),
             sum((1 if h==0 else 2)*(2*(n-h)**3+(n-h))//3 for h in range(n)))
        print("N",n,"kept",[p for p in ps if p**10<=n],"mean",F(m,n))
        assert den==((2*n**3+n)//3,(n**4+2*n**2)//3)
        for name,vec,scale in [('raw',f,1),('minus_one',[x-1 for x in f],1),
                               ('centered',[n*x-m for x in f],n)]:
            a,b=cubes(vec)
            u,v=F(a,den[0]*scale**4),F(b,den[1]*scale**8)
            assert 0<=u<=16 and 0<=v<=256
            print(name,"U2^4",u,"U3^8",v,"norms",show(dec(u).sqrt().sqrt()),show(dec(v).sqrt().sqrt().sqrt()))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    ledger()
    interfaces()
    omega_test()
    zero_band()
    cutoff()
    print("PASS: finite identities only")
