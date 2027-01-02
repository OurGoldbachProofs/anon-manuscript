"""Exact finite checks. Run with Python 3.10+ from any directory."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, lcm, comb
from pathlib import Path
import argparse
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")

@lru_cache(None)
def primesof(n):
    assert n>=1
    p=2
    out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        out.append(n)
    return tuple(out)

@lru_cache(None)
def phi(n):
    z=n
    for p in primesof(n):
        z-=z//p
    return z

@lru_cache(None)
def mu(n):
    primes=primesof(n)
    return 0 if any(n%(p*p)==0 for p in primes) else (-1)**len(primes)

@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1,n+1) if n%i==0)

def ram(b,n):
    g=gcd(b,n)
    return mu(b//g)*phi(b)//phi(b//g)

def product_of(terms):
    a=1
    for x in terms:
        a*=x
    return a

def local_T(q,h):
    return product_of(F(p*(p-(1 if h%p==0 else 2)), (p-1)**2) for p in primesof(q))

def chars(q):
    # Enumerate all characters on U(q) by adjoining cyclic cosets.
    L = phi(q)
    e = 1%q
    family=[{e:0}]
    for u in range(q):
        if gcd(u,q)!=1 or u in family[0]:
            continue
        z=u
        k=1
        while z not in family[0]:
            z=z*u%q
            k+=1
        ext=[]
        for tab in family:
            for j in range(L):
                if (k*j-tab[z])%L:
                    continue
                new={r*pow(u,l,q)%q:(a+l*j)%L for r,a in tab.items() for l in range(k)}
                assert len(new)==k*len(tab)
                ext.append(new)
        family=ext
    assert len(family)==L and all(len(c)==L for c in family)
    return family

def lifts():
    tested=0
    for q in range(1,91):
        cs=chars(q)
        units=list(cs[0])
        L=phi(q)
        for c in cs:
            assert all((c[x]+c[y]-c[x*y%q])%L==0 for x in units for y in units)
        for u in units:
            # Difference at (x,y) only depends on the quotient u.
            freq=Counter(c[u] for c in cs)
            assert sum(i*j*ram(L,x-y) for x,i in freq.items()
                       for y,j in freq.items())==L**2*phi(L)*(u==1%q)
        tested+=L
    rows=phases=local=0
    for Q in range(2,122,2):
        for h in range(0,Q,2):
            adm=[r for r in range(Q) if gcd(r*(h-r),Q)==1]
            assert F(Q*len(adm),phi(Q)**2)==local_T(Q,h)
            assert F(1)<=local_T(Q,h)<=F(Q,phi(Q))
            if Q&(Q-1)==0:
                assert local_T(Q,h)==2
            for d in (1,2,4):
                assert product_of(
                    F(p-len({0,h%p}),p)*F(p,p-1)**d for p in primesof(Q))==local_T(Q,h)*F(Q,phi(Q))**(d-2)
                local+=1
        for b in range(1,23):
            inv=pow(b,-1,Q) if gcd(b,Q)==1 else None
            for r in range(Q):
                residual=Counter(j for j in range(b) if gcd(r+Q*j,b*Q)==1)
                if inv and gcd(r,Q)==1:
                    assert (b*inv*r-r)%Q==0
                    residual[((b*inv-1)*r//Q)%b]-=mu(b)
                # Test simultaneous equality at every primitive b-th root.
                assert not sum(x*y*ram(b,i-j) for i,x in residual.items()
                               for j,y in residual.items())
                rows+=1
            if inv:
                iq=pow(Q,-1,b)
                assert (b*inv+Q*iq-1)%(b*Q)==0
                for h in range(0,Q,2):
                    for m in (0,1,7,23):
                        assert ram(b,m+h*iq)==ram(b,m*Q+h)
                        phases+=1
    for Q in (2**14,2*3*5*7*11*13,2**6*3**4*5):
        for h in (0,2,12,Q//2 - (Q//2)%2):
            assert F(Q*sum(gcd(r*(h-r),Q)==1 for r in range(Q)),phi(Q)**2)==local_T(Q,h)
    print("characters",tested,"CRT lift rows",rows,"target phases",phases,"local products",local)

def sieve_tail():
    collisions=0
    for p in (3,5,7,11,13,17,19,23):
        w=[F(abs(ram(p,h)),phi(p)**2) for h in range(p)]
        assert sum(w)/p == F(2,p*(p-1)) and sum(x*x for x in w)/p==F(1,(p-1)**3)
        for q in (2,6,10,14,210):
            if q%p==0:
                continue
            for t in range(1,p+1):
                frac=F(sum(gcd(x*(x+q*t),p)==1 for x in range(p)),p)
                assert frac*F(p,p-1)**2 <= (F(p,p-1) if t%p==0 else 1)
                for s in range(1,p+1):
                    positions=(0,q*t,q*s,q*(t+s))
                    ratio=F(p-len({x%p for x in positions}),p)*F(p,p-1)**4
                    assert ratio <= (1 if len({x%p for x in positions})==4 else F(p,p-1)**4)
                    collisions+=1
    dn=0
    for d in range(1,36,2):
        for e in range(1,36,2):
            if not mu(d)*mu(e):
                continue
            per=lcm(d,e)
            vals=[F(abs(ram(d,h)*ram(e,h)),(phi(d)*phi(e))**2) for h in range(per)]
            g=gcd(d,e)
            assert sum(vals)/per == F(2**(len(primesof(d//g))+len(primesof(e//g))),
                                    phi(g)**3*(d//g)*phi(d//g)*(e//g)*phi(e//g))
            for step in (2,6,210,1024):
                if gcd(step,per)!=1:
                    continue
                assert sum(vals[(2+m*step)%per] for m in range(per))==sum(vals)
                assert sum(vals[(2+m*step)%per] for m in range(per+per//2+1))<=2*sum(vals)
                dn+=1
    print("sieve root patterns",collisions,"tail period pairs",dn)

def cyclic(a,b):
    n=len(a)
    c=[0]*n
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[(i+j)%n]+=u*v
    return c

def fourier_coeffs(values):
    # Evaluate at powers of a primitive 8-th root. Return the four
    # integer basis coefficients, using zeta^4=-1.
    def add(j,l):
        return sum(a*(-1)**(k*j//4) for k,a in enumerate(values) if k*j%4==l)
    return [tuple(add(j,l) for l in range(4)) for j in range(8)]

def test_energy():
    # Integer rows with rational transforms on Z/8. Stationary impulses
    # and symmetric translates generate distinct level sets and collisions.
    checks=0
    bins=0
    for seed in range(1,29):
        rows=[]
        for m in range(5):
            a,b,c=(seed*(m+3)+2)%7,(3*seed+2*m)%8,(seed**2+m)%5
            rows.append([a,0,b,0,c,0,b,0])
        R=len(rows)
        N=len(rows[0])
        corr=[sum(v[i]*v[(i+h)%N] for v in rows for i in range(N)) for h in range(N)]
        spectra=[]
        for vec in rows:
            transform=fourier_coeffs(vec)
            assert all(not any(x[1:]) for x in transform)
            data=[x[0] for x in transform]
            spectra.append(data)
            additive=sum(vec[i]*vec[j]*vec[l]*vec[(j+l-i)%N] for i,j,l in product(range(N),repeat=3))
            assert N*additive==sum(a**4 for a in data)
        S=[sum(v[j]**2 for v in spectra) for j in range(N)]
        assert fourier_coeffs(corr)==[(s,0,0,0) for s in S]
        assert sum(S)==N*corr[0]
        for lev in (1,2,4,8,16,32,64,128,256,512,1024):
            A=[i for i in range(N) if lev<=S[i]<2*lev]
            if not A:
                continue
            for row,ft in zip(rows,spectra):
                U=max(sum(row),N)
                for h in range(1,7):
                    den=2**h
                    b=[abs(x) if j in A and U<den*abs(x)<=2*U else 0
                       for j,x in enumerate(ft)]
                    B=sum(x*x for x in b)
                    if B==0:
                        continue
                    assert U*sum(b)<=den*B
                    conv=b
                    for t in range(2,7):
                        prev=conv
                        conv=cyclic(b,prev)
                        E=sum(x*x for x in conv)
                        v=cyclic(conv,[prev[(-i)%N] for i in range(N)])
                        assert B**(2*t)<=N*max(row)*U**(2*t-1)*E
                        assert den*lev*E<=2*U*sum(x*y for x,y in zip(v,S))
                        assert sum(v)*U**(2*t-1)<=(den*B)**(2*t-1)
                        bins+=1
                for w in (4,12,20):
                    b=[abs(x) if j in A and abs(x)<=w else 0 for j,x in enumerate(ft)]
                    B=sum(x*x for x in b)
                    if B==0:
                        continue
                    conv=b
                    for t in range(2,7):
                        prev=conv
                        conv=cyclic(b,prev)
                        E=sum(x*x for x in conv)
                        # Rescale (142) with unnormalised row transforms.
                        assert B**(2*t) <= N*max(row)*sum(row)**(2*t-1)*E
                        v=cyclic(conv,[prev[(-i)%N] for i in range(N)])
                        assert sum(x*y for x,y in zip(v,b))==E
                        assert lev*E<=w*sum(x*y for x,y in zip(v,S))
                        assert sum(b)**2<=len(A)*B
                        checks+=1
    # Reach exponent 1/7 without constants exponential in the order.
    s=F(1,7)
    w=F(3,7)
    assert 1-2*w==s and 1/(1-s)==F(7,6)
    for t in range(2,5001):
        lo=F(7,4*t+2)
        hi=F(7,4*t-3)
        assert F(7,4*(t+1)-3)>=lo
        assert 1-lo*(1+(2*t-2)*w)==-lo*(2*t-1)*s
        assert -2+hi*(t-F(1,2)-w)==-hi*(t+F(1,2))*s
        if t==2:
            assert hi>=F(7,6)
    assert F(1,5)>(F(16,5)+F(5,4))/24
    assert F(39,20)-F(8,5)-F(5,32)>(F(8,5)+F(15,8))/24
    assert F(79,20)*(F(1,2)+F(1,500))<2
    print("energy checks",checks,"orders 2..5000, exact exponent",s)
    # Split each row at its own mean. Exact checks of both branches
    # at the endpoints of the affine overlap, plus an interior point.
    g=F(1,5)
    assert 1-2*F(2,5)==2*F(3,5)-1==g
    assert 1-F(4,5)==g
    for d in (F(2,5),F(1,2),F(3,5)):
        sigma=g+(d-F(2,5))/4
        assert d/2>=sigma
        for l in range(2,10000,2):
            lo=(l*d+sigma)/2
            hi=1-sigma+l*(d-sigma)
            if l==2:
                assert lo<=F(29,40)<F(4,5)
            assert hi>=lo+d
            assert 2*lo-l*d==sigma
            assert (1-hi+l*d)/(l+1)==sigma
            assert F(2*l+1,l+1)<2
    assert bins>0
    print("row bin energy checks",bins,"orders 2..5000, exact exponent",g,"log exponent",1-g)

def arbitrary_orbits():
    counts=Counter()
    for Q in (*range(4,82,2),90,126,210):
        for h in range(0,Q,2):
            B=Q//5+1
            M=8
            # Centring choices include a right endpoint and an interior term.
            star=M+(h//2+Q)%(M+1)
            X=star*Q+h
            up=2*M*Q+h
            prime={p for p in range(2,up) if primesof(p)==(p,)}
            old={p for p in prime if p<=B}
            rbar=lambda p:(h-p)%Q
            rep=lambda p:min(p%Q,rbar(p))
            bad={rep(p) for p in old.union(primesof(Q))}
            old_reps={rep(p) for p in old}
            fixed={r for r in range(Q) if rbar(r)==r}
            assert len(fixed)<=2
            bad.update(fixed)
            regular=[r for r in range(Q) if rep(r) not in bad and gcd(r*(h-r),Q)==1]
            assert all(rbar(r) in regular and rbar(r)!=r for r in regular)
            counts["fixed"]+=len(fixed)
            counts["orbits"]+=len(regular)//2
            for p in prime:
                if p<=B or rep(p) not in old_reps:
                    continue
                if h<=B:
                    assert p>=Q-B
                else:
                    assert p>=h-B
            L=43
            angle=(Q+h)%42+1
            for m in range(M,2*M+1):
                H=m*Q+h
                z=angle*(m-star)%L
                dist=min(z,L-z)
                for p in sorted(prime):
                    q=H-p
                    if q<p or q not in prime:
                        continue
                    assert rep(p)==rep(q)
                    if rep(p) in bad:
                        assert max(p,q)>B
                        counts["suppressed"]+=1
                        continue
                    assert p%Q in regular and q%Q in regular and p>B and q>B
                    sgn=1 if p%Q==rep(p) else -1
                    assert (q%Q==rep(q))==(sgn==-1)
                    # Shorter construction with either sign.
                    assert (1+sgn)*(1-sgn)==0
                    for d in (2,4,8):
                        mod=4*Q*L*d
                        shift=2*rep(p)+1
                        w=0
                        for c in range(d):
                            x=(2*d*angle*(2*p-X)-sgn*(shift+mod//d*c))%mod
                            y=(2*d*angle*(2*q-X)+sgn*(shift+mod//d*c))%mod
                            assert (x+y)%mod == z*(mod//L)
                            lo=0 if d==2 else mod//(2*d)
                            hi=mod//2-lo
                            assert x not in (lo,hi) and y not in (lo,hi)
                            w+=int(lo<x<hi)
                            active=lo<x<hi and lo<y<hi
                            if star==m or (d>2 and dist*d<L):
                                assert not active
                                counts["excluded phases"]+=1
                            if active and d==2 and 8*dist<L:
                                assert min((2*x)%mod,(-2*x)%mod)*L<=2*dist*mod
                                counts["near"]+=1
                            counts["color tests"]+=1
                        assert w==d//2-int(d!=2)
    assert all(counts[k] for k in ("suppressed","near","orbits","fixed","excluded phases"))
    assert F(1,3)<F(1,2) and F(1,8)<F(1,6)
    assert counts["orbits"]==6427 and counts["color tests"]==2075150
    print("general-step examples",dict(counts))

def segment_model_checks():
    # Coordinates in the prescribed-segment example use s*Q and 2*a.
    # Test all surviving integer positions, before primality sieving.
    tally=Counter()
    for Q in list(range(2,26,2))+[30,32,42,60]:
        K=F(Q,phi(Q))
        for h in range(0,Q,2):
            U={r for r in range(Q) if gcd(r*(h-r),Q)==1}
            T=local_T(Q,h)
            fixed={r for r in U if (2*r-h)%Q==0}
            assert len(fixed)<=2
            for L in (2,5,9):
                n=1<<(L-1).bit_length()
                D=n*Q
                assert L<=n<2*L and F(D,phi(D))==K
                lifts=[x for x in range(D) if gcd(x*(h-x),D)==1]
                assert len(lifts)==n*len(U)
                assert K*K*len(lifts)==D*T
                m=4
                W=1<<(m*L).bit_length()
                assert m*L<W<=2*m*L
                X=Q*(L+9)
                for center in {0,L//2,L-1}:
                    H0=X+h+Q*center
                    mid=H0//2
                    assert H0==2*mid
                    forced={p for p in range(1,2*X+1)
                            if p%Q in fixed and abs(p-mid)<=Q*L}
                    assert len(forced)<=2*(2*L+1)
                    tally["lists"]+=1
                    for t in (0,1,n//4):
                        near=[x for x in lifts if abs((x-mid)%D-D//2)<=Q*t]
                        assert len(near)<=(2*t+2)*len(U)
                        for r in U:
                            assert sum(x%Q==r for x in near)<=2*t+2
                        tally["boundary classes"]+=len(near)
                    for delta in range(-center,L-center):
                        H=H0+delta*Q
                        assert X<=H<=2*X
                        for p in range(1,H):
                            q=H-p
                            r,u=p%Q,q%Q
                            if r not in U or p in forced or q in forced:
                                continue
                            assert u in U and (h-r)%Q==u
                            if r==u:
                                assert (p-mid)*(q-mid)<0
                                a,b=(1 if p>mid else -1),(1 if q>mid else -1)
                                tally["fixed orbit pairs"]+=1
                            else:
                                a,b=(1,-1) if r<u else (-1,1)
                            s,z=a*(p-mid),b*(q-mid)
                            assert a+b==0 and s-z==a*Q*delta
                            hits=sum((s*m+Q*W*i)//(Q*W*m)!=(z*m+Q*W*i)//(Q*W*m)
                                     for i in range(m))
                            assert hits<=1 and (delta or hits==0)
                            tally["one mismatch"]+=hits
                            if (s+D//2)//D!=(z+D//2)//D:
                                assert abs((p-mid)%D-D//2)<=Q*abs(delta)
                                tally["centered crossings"]+=1
                            ep,eq=min(p,H0-p),min(q,H0-q)
                            assert abs(ep-eq)<=Q*abs(delta)
                            if not delta:
                                assert s==z and ep==eq
                                tally["reflections"]+=1
                            tally["positions"]+=1
    # Short arcs and conditioning on previously exposed indices.  Check
    # mean over colors for every shift, including endpoints.
    for d in (4,8,16):
        period=6*d
        def good(t):
            return int(3<=t%period<period//2-3)
        b=F(1,2)-F(1,d)
        for t in range(period):
            assert sum(good(t+j*6) for j in range(d))==d*b
            for j in range(-5,6):
                assert not good(t)*good(j-t)
                tally["short arc sums"]+=1
        for m in (2,4,6):
            @lru_cache(None)
            def win(t,r):
                return sum(comb(r,j)*b**j*(1-b)**(r-j)
                           for j in range(r+1) if t+j>m//2)
            pi=win(0,m)
            for bits in product((0,1),repeat=m):
                v,hits=F(1),0
                for i,z in enumerate(bits):
                    r=m-i-1
                    v+=(win(hits+1,r)-win(hits,r))*(z-b)/pi
                    hits+=z
                    assert v*pi==win(hits,r)
                    tally["conditional increments"]+=1
                assert v*pi==int(hits>m//2)
    # No quantitative equidistribution is used to force returns.
    for steps,mod in (((4,6),12),((1,4,15),37),((2,7,13),47)):
        for boxes in (2,3,5):
            for length in (24,99,201):
                cells=defaultdict(list)
                for x in range(length):
                    cells[tuple((step*x%mod)*boxes//mod for step in steps)].append(x)
                counts=Counter(abs(x-y) for cell in cells.values() for x in cell for y in cell)
                assert sum(counts.values())*boxes**len(steps)>=length**2
                assert max(counts.values())<=2*length
                assert 2*len(counts)*boxes**len(steps)>=length
                for x in counts:
                    assert all(min(x*step%mod,-x*step%mod)*boxes<mod for step in steps)
                    tally["common returns"]+=1
    assert tally["positions"]==939264
    print("prescribed segment model",dict(tally),flush=True)


def parseval_and_walk():
    # Squared absolute values summed over primitive roots, by Ramanujan sums.
    total=0
    for Q in range(2,18,2):
        for b in range(1,9):
            q=b*Q
            family=chars(q)
            units=list(family[0])
            size=phi(q)
            weights={x:((x*x+3*x+q)%13)-6 for x in units}
            original=sum(x*x for x in weights.values())
            transformed=sum(weights[x]*weights[y]*ram(size,c[x]-c[y])
                            for c in family for x in units for y in units)
            assert transformed==size*phi(size)*original
            # Complete additive transform on the lift coordinate.
            rows=[[x for x in units if x%Q==r] for r in range(Q)]
            energy=[sum(weights[x]*weights[y]*ram(d,(x-y)//Q)
                        for row in rows for x in row for y in row)
                    for d in divisors(b)]
            assert sum(energy)==b*original
            assert all(0<=v<=phi(d)*b*original for v,d in zip(energy,divisors(b)))
            total+=1
    print("Weighted character and lift Parseval tests",total)
    assert {r for r in range(30) if gcd(r*(2-r),30)==1}=={1,13,19}
    # Projection onto the kernel of a row of ones. Check the drift
    # and squared displacement averaged over every sign increment.
    trials=0
    for n in range(2,9):
        columns=[(i%4-1,(3*i+1)%5-2) for i in range(n)]
        gram=[[sum(x*y for x,y in zip(u,v)) for v in columns] for u in columns]
        diagonal=[gram[i][i] for i in range(n)]
        drift=motion=0
        for bits in product((-1,1),repeat=n):
            step=[n*x-sum(bits) for x in bits]
            assert sum(step)==0
            motion+=sum(x*x for x in step)
            drift+=sum(step[i]*step[j]*gram[i][j] for i in range(n)
                       for j in range(n) if i!=j)
            trials+=1
        assert motion==(1<<n)*n*n*(n-1)
        assert drift==(1<<n)*n*(sum(diagonal)-sum(map(sum,gram)))
        assert drift<=(1<<n)*n*n*max(diagonal)
    print("Projected sign increments",trials)

def publication(tex, summary):
    forbidden = r'isoplex|torsira|moark|codex|antigravity|factgraph|wave\s*\d|#\d{4,}|probe|/(?:Volumes|Users|home|tmp)/|\b(?:CPU|macOS|Linux|Darwin|Apple|M4|hostname|control_plane|agent_board)\b|\b\d+\.\d+\.\d+\b|\?\?|\\boxed'
    for document in (tex, summary):
        match = re.search(forbidden, document, re.I)
        assert not match, match
    assert tex.count(r'\author{Anon.}') == 1
    assert re.search(r'\\end\{abstract\}\s*\\tableofcontents',tex)
    assert not re.search(r'(?<!\\displaystyle)\\lim\b',tex)
    assert not re.search(r'\\begin\{(?:theorem|definition|lemma)\}\[',tex)
    assert all(s.count(r'\subsection{')<=3 for s in tex.split(r'\section{'))
    for token in ('1/7','1/5','24943007',r'\label{band}',r'\label{point}',r'\label{partition}'):
        assert token in tex
    assert local_T(30,0)==F(15,4) and local_T(30,2)==F(45,32)
    assert (local_T(30,0)/local_T(30,2))**2==F(64,9)
    print("Publication checks and Q=30 example OK")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--dry',action='store_true')
    parser.add_argument('--stdin',action='store_true', help="read TeX and summary separated by a null byte")
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    if args.stdin:
        tex,summary=sys.stdin.read().split(chr(0))
    else:
        tex,summary=((root/name).read_text(encoding='utf8') for name in ('paper/main.tex','MANUSCRIPT.md'))
    publication(tex,summary)
    if args.dry:
        print("Dry run only")
        return
    lifts()
    parseval_and_walk()
    sieve_tail()
    test_energy()
    arbitrary_orbits()
    segment_model_checks()
    print("PASS")

if __name__=='__main__':
    main()
