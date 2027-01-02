#!/usr/bin/env python3
"""Independent checks for the restricted affine pair problem. Python 3.10+.

--dry runs only the argument/format check. With no options this file reads
the two manuscripts and enumeration log, makes no subprocess calls and runs every suite on a single CPU.
--only NAME selects a diagnostic suite and never prints the final marker.
All endpoints and rounding decisions use integers or Fraction.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Rat
from itertools import combinations, product
from math import comb, isqrt, prod
from random import Random
from sys import flags, version_info

# Polynomial tuples list coefficients in order of increasing degree.
Z, ONE, T = (), (1,), (0,1)


def trim(a):
    i = len(a)
    while i and a[i-1]==0:
        i -= 1
    return tuple(a[:i])


def coef(a,i):
    return a[i] if 0<=i<len(a) else 0


def digits(x,q,length=0):
    v = []
    while x or len(v)<length:
        x,y = divmod(x,q)
        v.append(y)
    return tuple(v)


def encode(a,q):
    v = 0
    for x in reversed(a):
        v = v*q+x
    return v


def monomial(n,c=1):
    return (0,)*n+(c,) if c else Z


def gen_vectors(q,n):
    assert n>=0
    return product(range(q),repeat=n)


DEFS = {
    2:(2,T), 3:(3,T), 4:(2,(1,1,1)), 5:(5,T), 7:(7,T),
    8:(2,(1,1,0,1)), 9:(3,(1,0,1)), 11:(11,T), 13:(13,T),
    16:(2,(1,1,0,0,1)), 25:(5,(2,0,1)), 27:(3,(1,2,0,1)),
    49:(7,(1,0,1))
}


class Field:
    """Base fields and small residue extensions."""
    def __init__(self,q,parent=None,modulus=None):
        if parent is None:
            p,mod = DEFS[q]
            self.p,self.r = p,len(mod)-1
            assert p**self.r==q
            v = [digits(i,p,self.r) for i in range(q)]
            def plus(x,y):
                return encode([(a+b)%p for a,b in zip(v[x],v[y])],p)
            def times(x,y):
                z = [0]*(2*self.r-1)
                for i,a in enumerate(v[x]):
                    for j,b in enumerate(v[y]):
                        z[i+j] += a*b
                for h in range(len(z)-1,self.r-1,-1):
                    for j,c in enumerate(mod[:-1]):
                        z[h-self.r+j] -= c*z[h]
                return encode([c%p for c in z[:self.r]],p)
        else:
            self.p,self.r = parent.p,parent.r*(len(modulus)-1)
            assert q==self.p**self.r and parent.irred(modulus)
            v = [digits(i,parent.q) for i in range(q)]
            def plus(x,y):
                return encode(parent.add(v[x],v[y]),parent.q)
            def times(x,y):
                return encode(parent.mod(parent.mul(v[x],v[y]),modulus),parent.q)
        self.q = q
        self.a = [[plus(x,y) for y in range(q)] for x in range(q)]
        self.m = [[times(x,y) for y in range(q)] for x in range(q)]
        self.neg = [row.index(0) for row in self.a]
        self.subt = [[row[b] for b in self.neg] for row in self.a]
        self.inv = [None]+[self.m[i].index(1) for i in range(1,q)]
        self.fr = [self.pow(i,self.p) for i in range(q)]
        self.root = [self.fr.index(i) for i in range(q)]
        self.tr = []
        for i in range(q):
            t,y = 0,i
            for _ in range(self.r):
                t = self.a[t][y]
                y = self.fr[y]
            assert t<self.p and y==i
            self.tr.append(t)
        assert Counter(self.tr)=={i:q//self.p for i in range(self.p)}

    def pow(self,x,n):
        ans = 1
        while n:
            if n&1:
                ans = self.m[ans][x]
            x,n = self.m[x][x],n//2
        return ans

    def sum(self,it):
        s = 0
        for v in it:
            s = self.a[s][v]
        return s

    def box(self,d):
        assert d>=0
        return (digits(j,self.q) for j in range(self.q**d))

    def monics(self,d):
        return (v+ONE for v in gen_vectors(self.q,d))

    def random(self,rng,d,monic=False):
        x = tuple(rng.randrange(self.q) for _ in range(d))
        return x+ONE if monic else trim(x)

    def add(self,x,y):
        if len(x)>len(y):
            x,y = y,x
        return trim([self.a[b][y[i]] for i,b in enumerate(x)]+list(y[len(x):]))

    def minus(self,x):
        return tuple(self.neg[b] for b in x)

    def sub(self,x,y):
        return self.add(x,self.minus(y))

    def scale(self,x,c):
        return tuple(self.m[c][v] for v in x) if c else Z

    def mul(self,x,y):
        if not x or not y:
            return Z
        z = [0]*(len(x)+len(y)-1)
        for i,c in enumerate(x):
            if c:
                row = self.m[c]
                for j,b in enumerate(y):
                    z[i+j] = self.a[z[i+j]][row[b]]
        return tuple(z)

    def prod(self,*args):
        u = ONE
        for x in args:
            u = self.mul(u,x)
        return u

    def div(self,x,y):
        assert y
        if len(x)<len(y):
            return Z,x
        v = [0]*(len(x)-len(y)+1)
        rem = list(x)
        for i in reversed(range(len(v))):
            b = self.m[rem[i+len(y)-1]][self.inv[y[-1]]]
            v[i] = b
            if b:
                row = self.m[b]
                for j,c in enumerate(y):
                    rem[i+j] = self.subt[rem[i+j]][row[c]]
        return trim(v),trim(rem[:len(y)-1])

    def mod(self,x,y):
        return self.div(x,y)[1]

    def quo(self,x,y):
        u,r = self.div(x,y)
        assert not r
        return u

    def gcd(self,x,y):
        while y:
            x,y = y,self.mod(x,y)
        return self.scale(x,self.inv[x[-1]]) if x else x


    def power(self,x,n,M=None):
        r = ONE
        while n:
            if n&1:
                r = self.mul(r,x)
                if M:
                    r = self.mod(r,M)
            n //= 2
            if n:
                x = self.mul(x,x)
                if M:
                    x = self.mod(x,M)
        return r

    def invmod(self,x,M):
        u,v = ONE,Z
        while M:
            k,r = self.div(x,M)
            u,v = v,self.sub(u,self.mul(k,v))
            x,M = M,r
        assert len(x)==1
        return self.scale(u,self.inv[x[0]])

    def der(self,x,j=1):
        return trim([self.m[comb(i,j)%self.p][x[i]] for i in range(j,len(x))])

    def rootpoly(self,x):
        assert not self.der(x)
        return tuple(self.root[b] for b in x[::self.p])

    def wr(self,x,y):
        return self.sub(self.mul(x,self.der(y)),self.mul(y,self.der(x)))

    def conj(self,x):
        return tuple(self.fr[i] for i in x)

    def irred(self,x):
        assert len(x)>1 and x[-1]==1
        if len(x)>2 and not x[0]:
            return False
        t = T
        for _ in range((len(x)-1)//2):
            t = self.power(t,self.q,x)
            if self.gcd(x,self.sub(t,T))!=ONE:
                return False
        return True

    def mu(self,x):
        # For squarefree x the dimension of the q-Frobenius fixed space
        # is the number of irreducible factors.
        assert x
        if self.gcd(x,self.der(x))!=ONE:
            return 0
        n,mat = len(x)-1,[]
        t,y = self.power(T,self.q,x),ONE
        for j in range(n):
            a = self.sub(y,monomial(j))
            mat.append([coef(a,i) for i in range(n)])
            y = self.mod(self.mul(y,t),x)
        return (-1)**(n-rank(self,mat))


def rref(k,mat,cols):
    a = [list(r) for r in mat]
    piv = []
    for j in range(cols):
        i = next((i for i in range(len(piv),len(a)) if a[i][j]),None)
        if i is None:
            continue
        u = len(piv)
        piv.append(j)
        a[u],a[i] = a[i],a[u]
        a[u] = [k.m[v][k.inv[a[u][j]]] for v in a[u]]
        for h,row in enumerate(a):
            if h!=u and row[j]:
                rr = k.m[row[j]]
                a[h] = [k.subt[x][rr[y]] for x,y in zip(row,a[u])]
    return a,piv


def rank(k,mat):
    return len(rref(k,mat,len(mat[0]))[1]) if mat else 0


def solve(k,columns,b):
    n = max(map(len,[b]+columns))
    a,piv = rref(k,[[coef(c,i) for c in columns+[b]] for i in range(n)],len(columns))
    if any(r[-1] for r in a[len(piv):]):
        return None
    x = [0]*len(columns)
    for i,j in enumerate(piv):
        x[j] = a[i][-1]
    return tuple(x)


def det(k,mat):
    a,ans = [list(r) for r in mat],1
    for j in range(len(a)):
        i = next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j] = a[j],a[i]
            ans = k.neg[ans]
        ans = k.m[ans][a[j][j]]
        for r in range(j+1,len(a)):
            b = k.m[a[r][j]][k.inv[a[j][j]]]
            a[r] = [k.subt[x][k.m[b][y]] for x,y in zip(a[r],a[j])]
    return ans


def resultant(k,F,G):
    n = len(F)-1
    assert F[-1]==1
    return det(k,[[coef(k.mod(k.mul(monomial(i),G),F),j)
                   for j in range(n)] for i in range(n)])


def primes(k,d,count):
    out = []
    for x in k.monics(d):
        if k.irred(x):
            out.append(x)
            if len(out)==count:
                break
    assert len(out)==count
    return out


def coords(v,n):
    return [coef(v,i) for i in range(n)]


def colrank(k,cols):
    n = max(map(len,cols),default=0)
    return rank(k,[coords(c,n) for c in cols])


def check_fields():
    rng = Random(33019)
    for q in DEFS:
        k = Field(q)
        p = k.p
        assert all(Counter(k.tr[k.m[x][y]] for y in range(q)) ==
                   {i:q//p for i in range(p)} for x in range(1,q))
        cnt = 0
        for n in (3,4,5,6,8,9):
            for j in range(36):
                f = k.random(rng,n,True)
                if j%8==0:
                    f = k.mul(k.power(k.random(rng,1,True),2),k.random(rng,n-2,True))
                comps = [trim([k.root[x] for x in f[i::p]]) for i in range(p)]
                u = Z
                for i,g in enumerate(comps):
                    u = k.add(u,k.mul(monomial(i),k.power(g,p)))
                assert u==f
                df = k.der(f)
                assert all(df[i]==0 for i in range(p-1,len(df),p))
                assert not k.der(k.power(f,p))
                if p!=2:
                    disc = resultant(k,f,df)
                    if (n*(n-1)//2)%2:
                        disc = k.neg[disc]
                    sign = k.pow(disc,(q-1)//2)
                    assert sign in (0,1,k.neg[1])
                    assert k.mu(f)==(-1)**n*(-1 if sign==k.neg[1] else sign)
                    assert k.mu(f)==k.mu(k.conj(f))
                else:
                    assert k.power(k.rootpoly(df),2)==df
                cnt += 1
        if q>p:
            assert not k.der(monomial(p)) and p%q and k.fr[p]!=p
        print("FIELD",q,"p",p,"Tr1",k.tr[1],"Cartier/sign trials",cnt)


def least(k,x):
    t = T
    for j in range(1,(len(x)-1)//2+1):
        t = k.power(t,k.q,x)
        if k.gcd(x,k.sub(t,T))!=ONE:
            return j
    return len(x)-1


def check_empty():
    for q,n,pi,e,a,r,h,top in [
            (4,10,(2,1,1),2,1,(2,),ONE,0),
            (4,10,(3,1,1),2,1,(3,),ONE,0),
            (5,8,T,3,2,ONE,monomial(4,2),0),
            (8,6,(2,1),2,1,(3,7),(2,2,5,6,1,7),1)]:
        k = Field(q)
        assert k.irred(pi)
        Q = k.power(pi,e)
        assert k.gcd(k.mul(r,k.add(r,h)),Q)==ONE
        if q==4:
            assert Q==(k.fr[pi[0]],0,1,0,1) and k.gcd(Q,k.der(Q))==Q
        base = k.add(monomial(n),monomial(n-1,top))
        base = k.add(base,k.sub(r,k.mod(base,Q)))
        hist = Counter()
        sets = defaultdict(set)
        for w in k.box(n-a-len(Q)+1):
            x = k.add(base,k.mul(Q,w))
            y = k.add(x,h)
            assert x[n-a:n]==(0,)*(a-1)+(top,) and k.mod(x,Q)==r
            i,j = least(k,x),least(k,y)
            hist[i,j] += 1
            if q==4:
                g = k.quo(k.sub(x,r),Q)
                assert len(g)==7 and g[5]==0
                assert (min(i,j)>1)==all(k.mod(g,(t,1)) in (Z,k.mod(pi,(t,1)))
                                         for t in range(q))
            if q==5 and i==n:
                sets[x[5],x[3]].add(x[4])
            if min(i,j)>1:
                for u,z in ((x,i),(y,j)):
                    assert (z==n)==all(k.mod(u,f) for d in range(2,n//2+1)
                                       for f in k.monics(d))
        assert hist[n,n]==0 and sum(hist.values())==q**(n+1-len(Q)-a)
        lin = sum(v for (i,j),v in hist.items() if min(i,j)>1)
        if q==4:
            assert lin==64
        if q==5:
            assert sum(map(len,sets.values()))==16
            assert all(s.isdisjoint({(x+2)%5 for x in s}) for s in sets.values())
            table = [[sum(2**x for x in sets[i,j]) for j in range(5)] for i in range(5)]
            assert table==[[0,0,0,0,0],[0,16,0,1,3],[0,0,3,16,1],
                           [0,1,16,3,0],[0,3,1,0,16]]
            print("GF5_BITSETS",table)
        print("EMPTY",q,n,"Q",Q,"r",r,"lifts",sum(hist.values()),"pass linear",lin,
              "prime X",sum(v for (i,j),v in hist.items() if i==n),
              "prime Y",sum(v for (i,j),v in hist.items() if j==n),
              "min factor degree of XY",{i:sum(v for t,v in hist.items()
                    if min(t)==i) for i in sorted(set(map(min,hist)))})


def check_deep():
    # All classes at seven shifts with an independent
    # polynomial multiple sieve and no quotient-pair convolution.
    k = Field(4)
    Q = (3,0,1,0,1)
    n = 10
    size = 4**n
    alive = bytearray([1])*size
    for d in range(1,6):
        for t in k.monics(d):
            if not k.irred(t):
                continue
            values = [encode(t[:-1],4)*4**(n-d)]
            digits0 = [encode(k.scale(t,j),4) for j in range(4)]
            for u in range(n-d):
                values = [v^(z<<(2*u)) for z in digits0 for v in values]
            for z in values:
                alive[z] = 0
    assert sum(alive)==104754
    targets = {1:(6,18,6772),2:(2,16,6772),4:(0,19,9750),20:(0,28,14512),
               262144:(0,21,9522),288397:(0,13,6066),1048575:(0,23,10940)}
    lookup = {}
    for z,v in enumerate(alive):
        if v:
            f = digits(z+size,4)
            r = k.mod(f,Q)
            lookup[z] = encode(r,4),f[9]
    for h,(empty,large,expected) in targets.items():
        H = digits(h,4)
        cells = {(encode(r,4),t):0 for r in k.box(4) if k.gcd(Q,k.mul(r,k.add(r,H)))==ONE
                 for t in range(4)}
        for z,key in lookup.items():
            if alive[z^h]:
                cells[key] += 1
        assert len(cells)==896 and sum(cells.values())==expected
        holes = sorted(key for key,v in cells.items() if not v)
        assert len(holes)==empty and max(cells.values())==large
        dH = encode(k.mod(H,Q),4),H[9] if len(H)>9 else 0
        for (r,x),v in cells.items():
            assert cells[r^dH[0],x^dH[1]]==v
        if h in (1,2):
            assert holes==([(v,0) for v in (2,3,16,17,18,19)] if h==1 else [(53,3),(55,3)])
        print("GF4_DEEP H",h,"classes",len(cells),"pairs",expected,
              "empty (residue code,top)",holes)


def check_census():
    # All offsets by direct subtraction in quotient coordinates.
    for q,n,a,Q in [(2,9,1,(0,0,1,0,1)),(3,6,1,(0,0,0,1)),
                    (4,6,1,(3,0,1)),(5,5,1,(0,0,0,1)),
                    (7,4,1,(0,0,1)),(8,4,1,(0,0,1)),(9,4,1,(0,0,1))]:
        k = Field(q)
        f = len(Q)-1
        w = n-a-f
        if q==2:
            assert not k.mod(Q,(0,1,1))
        cs = {(r,h):[] for r in k.box(f) if k.gcd(r,Q)==ONE for h in gen_vectors(q,a)}
        count = 0
        for x in k.monics(n):
            if k.irred(x):
                u,r = k.div(x,Q)
                cs[r,x[n-a:n]].append(encode(u[:w],q))
                count += 1
        assert sum(len(v) for v in cs.values())==count
        by_d = {}
        for d in range(1,n+1):
            if n%d==0:
                by_d[d] = (q**d-sum(j*v for j,v in by_d.items() if d%j==0))//d
        assert count==by_d[n]
        V = list(k.box(w))
        special = {(7,6):(605052,315021),(8,1):(1605184,776146),
                   (9,3):(3779136,1752656)}
        tot,zeros,pairs = 0,0,0
        for l in range(1,q):
            dif = [[encode(k.sub(y,k.scale(x,l)),q) for y in V] for x in V]
            trials,null,pt = 0,0,0
            for ax,X in cs.items():
                for ay,Y in cs.items():
                    tab = [0]*len(V)
                    for i in X:
                        r = dif[i]
                        for j in Y:
                            tab[r[j]] += 1
                    if ax==ay and l==1:
                        assert tab[0]==len(X)
                        tab = tab[1:]
                    trials += len(tab)
                    null += tab.count(0)
                    pt += sum(tab)
            if (q,l) in special:
                assert (trials,null)==special[q,l]
            tot,zeros,pairs = tot+trials,zeros+null,pairs+pt
        assert tot==(q-1)*len(cs)**2*q**w-len(cs)
        assert pairs==(q-1)*count**2-count
        print("CENSUS",q,n,"Q",Q,"a",a,"all slopes legal",tot,
              "empty",zeros,"ordered pairs",pairs)


def check_binary():
    k = Field(2)
    n = 16
    h = k.power((0,1,1),2)
    assert not k.der(h)
    # Sieve by padded products of monics, implemented separately in bits.
    def times(x,y):
        t = 0
        while y:
            if y&1:
                t ^= x
            y >>= 1
            x <<= 1
        return t
    comp = set()
    for d in range(1,n//2+1):
        for u in range(1<<d,2<<d):
            for v in range(1<<(n-d),2<<(n-d)):
                comp.add(times(u,v))
    irr = set(range(1<<n,2<<n))-comp
    assert len(irr)==4080
    pairs = [digits(x,2) for x in irr if x^encode(h,2) in irr]
    assert len(pairs)==842 and not any(x^1 in irr for x in irr)
    for Q,goal in [((0,0,0,1,0,1),21),((1,0,1,0,1),18)]:
        tab = {(r,t):0 for r in k.box(len(Q)-1) if k.gcd(k.mul(r,k.add(r,h)),Q)==ONE
               for t in gen_vectors(2,2)}
        for x in pairs:
            tab[k.mod(x,Q),x[n-2:n]] += 1
        assert len(tab)==32 and min(tab.values())==goal
        print("BINARY",n,"T(T+1)|H and H'=0",h,"Q",Q,"a=2 classes",len(tab),
              "pairs",sum(tab.values()),"range",min(tab.values()),max(tab.values()))


def check_as():
    print("E8 two-coordinate Artin-Schreier sums")
    rng = Random(378022)
    for q,d in [(2,1),(4,1),(8,1),(2,4),(2,5),(4,3),(8,2)]:
        k = Field(q)
        pi = primes(k,d,1)[0]
        N = q**d
        L = Field(N,k,pi)
        # With M not constant, the derivative has a shear term.
        M = k.add(k.power(pi,2),k.add(pi,ONE))
        jets = {(encode(k.mod(k.mul(M,w),pi),q),
                 encode(k.mod(k.der(k.mul(M,w)),pi),q)) for w in k.box(2*d)}
        assert len(jets)==N*N and k.mod(k.der(M),pi)
        cases = [()]
        for b in (1,2):
            if N<=8:
                js = sorted(jets)
                cases.extend(product(js,repeat=b))
                assert sum(len(set(cube(L,h)[0]))==2**b for h in product(js,repeat=b)) == (
                       prod(N-2**j for j in range(b))*N**b)
        for b in range(1,min(5,L.r)+1):
            for _ in range(12):
                cases.append(tuple((rng.randrange(N),rng.randrange(N)) for _ in range(b)))
                cases.append(tuple((1<<i,rng.randrange(N)) for i in range(b)))
        done,bad,holes,cubic_max,osc = 0,0,0,0,0
        for inc in cases:
            av,bw = cube(L,inc)
            if len(set(av))!=len(av):
                bad += 1
                continue
            done += 1
            c = rng.randrange(1,N)
            a,m,inv,tr = L.a,L.m,L.inv,L.tr
            s = [0]*N
            num = [[L.pow(a[w][z],3) for z in bw] for w in range(N)]
            deriv = 0
            # Formal derivative of the root polynomial is constant.
            for v in range(N):
                if v in av:
                    continue
                den = [a[v][z] for z in av]
                cc = [m[c][inv[x]] for x in den]
                A = L.sum(cc)
                assert A
                dx = m[A][inv[c]]
                for x in den:
                    dx = m[dx][x]
                assert not deriv or deriv==dx
                deriv = dx
                possible = [h for h in range(N)
                            if a[L.root[m[A][h]]][m[A][m[h][h]]]==0]
                assert len(possible)<=4 and all(h==0 or L.pow(h,3)==inv[A]
                                              for h in possible)
                t = 0
                for w in range(N):
                    z = 1-2*tr[L.sum(m[x][y] for x,y in zip(cc,num[w]))]
                    s[w] += z
                    t += z
                assert t*t<=len(possible)*N
                cubic_max = max(cubic_max,abs(t))
            holes += len(set(bw))
            for w in range(N):
                if w not in bw:
                    assert (s[w]+1)**2<=4*(len(av)-1)**2*N
                    osc += 1
            assert sum(s)**2<=4*N*(N-len(av))**2
        print("TWO_JETS",q,"pi degree",d,"N",N,"jet pairs",len(jets),
              "independent",done,"collisions",bad,"Weil rows",osc,
              "excluded w for poles",holes,"max cubic sum",cubic_max)


def cube(L,h):
    a,b = [0],[0]
    for x,y in h:
        a += [L.a[v][x] for v in a]
        b += [L.a[v][y] for v in b]
    return a,b


def crt(k,factors):
    u,M = Z,ONE
    for r,p in factors:
        t = k.mod(k.mul(k.sub(r,u),k.invmod(M,p)),p)
        u,M = k.add(u,k.mul(M,t)),k.mul(M,p)
        assert k.mod(u,p)==k.mod(r,p)
    return u,M


def abs_sign(k,x,pi):
    x = k.mod(x,pi)
    y = Z
    for _ in range(k.r*(len(pi)-1)):
        y = k.add(y,x)
        x = k.mod(k.mul(x,x),pi)
    assert y in (Z,ONE)
    return 1 if not y else -1


def simple_sign(k,F,z,pi):
    # The two Hasse coefficients and the two coordinates are extracted
    # independently of the factor counter. Use trace of the square.
    F0 = k.mod(k.add(F,k.power(z,2)),pi)
    if not F0:
        return 0
    F2 = k.mod(k.add(k.der(F,2),k.power(k.der(z),2)),pi)
    F3 = k.mod(k.der(F,3),pi)
    assert F3==k.mod(k.power(k.der(k.rootpoly(k.der(F))),2),pi) and F3
    den = k.prod(F0,F3,F3)
    val = k.prod(F2,F2,F2,k.invmod(den,pi))
    return abs_sign(k,val,pi)


def check_chen():
    rng = Random(67194)
    for q in (2,4,8):
        k = Field(q)
        # Both a simple and a repeated factor of Q. F' is K^2.
        B = primes(k,2,1)[0]
        D,R = primes(k,3,2)
        G = k.prod(B,D,R)
        pi0,pi1 = T,(1,1)
        Q = k.prod(pi0,pi1,pi1)
        lam = q-1
        total,nonzero,zero,pairs,exact = 0,0,0,0,0
        for rep,defect in [(1,0),(1,1),(2,0),(2,1),(2,3),(3,5),(4,7)]:
            # Fill K by distinct primes not meeting G.
            others = primes(k,4,3)+primes(k,5,1 if rep==1 else 3)
            if defect>=3:
                others += primes(k,6,1)
            if rep>=3:
                others += primes(k,7,2 if rep==3 else 4)
            simple = [pi0]+([pi1] if rep==1 else [])+others
            K = k.prod(pi0,k.power(pi1,rep),*others)
            rts = [(k.mul(K,k.power(T,q**(len(t)-1)//2,t)),t) for t in (B,D,R)]
            u,M = crt(k,rts+[(ONE,pi0),(ONE,pi1)])
            assert M==k.prod(G,pi0,pi1)
            ud = len(K)-1+(defect+1)//2
            U = k.add(u,k.mul(M,k.random(rng,ud-len(M)+1,True)))
            F = k.add(k.prod(T,K,K),k.mul(U,U))
            N = len(F)-1
            assert N-1-2*(len(K)-1)==defect and k.der(F)==k.mul(K,K)
            C = k.quo(F,G)
            assert k.gcd(C,k.mul(G,Q))==ONE and k.wr(k.mul(B,D),k.mul(C,R))==k.der(F)
            n = len(C)-1
            A = k.random(rng,n-len(B)+1,True)
            while k.gcd(A,k.prod(B,Q,k.der(A)))!=ONE:
                A = k.random(rng,n-len(B)+1,True)
            X = k.mul(B,A)
            H = k.sub(C,k.scale(X,lam))
            assert H and coef(H,n)==k.subt[1][lam] and k.gcd(X,Q)==ONE
            if q==2:
                assert not k.mod(H,(0,1,1))
            # Model J=1, a=2, j=0, h_j=2. Construct a full residue fibre.
            a = 2
            b,S,f = len(B)-1,len(D)+len(R)-2,len(Q)-1
            m = n-b
            c = (m-a-S-2*f+1)//2
            e0 = b+S+f+c-2
            assert N==2*b+S+m and N-2*(e0-1)>=a+5
            exceptional = k.power(pi1,6*rep+1 if rep>1 else 0)
            multiplier = k.scale(k.mul(G,Q),k.root[lam])
            free = k.quo(exceptional,k.gcd(exceptional,multiplier))
            h = min({2:5,4:3,8:2}[q],c-2-(len(free)-1)-3*defect)
            assert h>=1
            for step in (0,1):
                zbase = k.mul(multiplier,k.random(rng,c-2)) if step else Z
                const = set()
                local = set()
                nz = 0
                for w in k.box(h):
                    z = k.add(zbase,k.prod(multiplier,free,w))
                    assert len(z)<=e0 and z[ max(e0-3*defect,0):]==zbase[max(e0-3*defect,0):]
                    assert k.mod(z,exceptional)==k.mod(zbase,exceptional)
                    Fw = k.add(F,k.mul(z,z))
                    Cw = k.quo(Fw,G)
                    Xw = k.scale(k.sub(Cw,H),k.inv[lam])
                    assert not k.mod(Xw,B) and k.mod(Xw,Q)==k.mod(X,Q) and Xw[n-a:]==X[n-a:]
                    assert k.der(Fw)==k.der(F)
                    signs = [simple_sign(k,F,z,t) for t in simple]
                    local.add(signs[0])
                    obs = k.mu(Cw)
                    if total%13==0:
                        assert obs==k.mu(G)*k.mu(Fw)
                        exact += 1
                    if prod(signs):
                        const.add(obs*prod(signs))
                        nz += 1
                    else:
                        assert not obs
                        zero += 1
                    nonzero += bool(obs)
                    total += 1
                assert len(const)<=1 and 0 not in const
                pairs += nz*(nz-1)//2
                if q==2:
                    assert local=={-1,1}
        # Changing the simple Q derivative can flip a sign in every field.
        # For even extension degree Tr(1) is zero. Allow a rescaled cubic.
        t = next(i for i in range(q) if k.tr[i])
        f = k.add(ONE,monomial(3,k.inv[t]))
        assert [simple_sign(k,f,v,T) for v in (Z,T)]==[1,-1]
        print("CHEN",q,"actual BDRC","defects 0,1,3,5,7","powers 13,19,25 frozen","total",total,
              "nonzero",nonzero,"poles",zero,"within-fibre pairs",pairs,
              "extra full norms",exact,"simple Q sign flip",t)


def smooth_small(k,x,y):
    t = T
    for _ in range(y):
        t = k.power(t,k.q,x)
        g = k.gcd(x,k.sub(t,T))
        while g!=ONE:
            x = k.quo(x,g)
            if x==ONE:
                return True
            g = k.gcd(g,x)
    return x==ONE


def check_squares():
    for q in (2,4,8,16):
        k = Field(q)
        B = primes(k,2,1)[0]
        count = 0
        for l in range(9 if q==2 else 5 if q==4 else 3 if q==8 else 2):
            hist = Counter()
            for z in k.box(2+l):
                y = k.rootpoly(k.der(k.mul(B,z)))
                assert len(y)<=2+l//2
                if not y:
                    assert k.mul(B,k.power(k.rootpoly(k.quo(z,B)),2))==z
                hist[y] += 1
                count += 1
            assert len(hist)==q**(2+l//2) and set(hist.values())=={q**((l+1)//2)}
        D,R = primes(k,3,2)
        J = k.prod(T,T,(1,1))
        Q = k.prod(T,T,T)
        I = k.power(k.mul(Q,J),2)
        B0 = k.mul(B,D)
        for l in (1,4,7,24):
            ys = [k.rootpoly(k.der(k.prod(B0,I,monomial(i))))
                  for i in range(len(B0)-1+l)]
            assert colrank(k,ys)==len(B0)-1+l//2
            assert all(not k.mod(y,k.mul(Q,J)) for y in ys)
        assert len({k.mod(k.prod(B0,I,w,w),R) for w in k.box(3)})==q**3
        for s in (1,2,3,4,5,6):
            for m in (s+1,s+4,s+13):
                P = primes(k,s,1)[0]
                ys = [k.rootpoly(k.der(k.mul(P,monomial(i)))) for i in range(m)]
                assert colrank(k,ys)==(m+s)//2
        print("SQRT",q,"exhaustive inputs",count,"R orbit",q**3,
              "overlap deg product",len(I)-1,"image ranks 22")


def check_collision():
    rng = Random(11804)
    for q in (2,4,8):
        k = Field(q)
        Q = k.mul(T,T)
        b = 7
        # Same top digit and same class mod T^2. The first-key collision
        # has two DISTINCT rough denominators and no large starting square.
        classes = {}
        for t in k.monics(b):
            if not k.irred(t):
                continue
            key = (t[b-1],k.mod(t,Q))
            if key in classes:
                B1,B2 = classes[key],t
                break
            classes[key] = t
        g = k.add(B1,B2)
        assert g and len(g)<b and not k.mod(g,Q)
        for _ in range(10000):
            W1 = k.random(rng,b+1,True)
            W2 = k.add(W1,g)
            A = k.add(k.mul(W1,W1),k.mul(B1,g))
            n = b+len(A)-1
            if k.gcd(A,k.prod(k.der(A),B1,B2,Q))!=ONE:
                continue
            if not smooth_small(k,W1,isqrt(n)) or not smooth_small(k,W2,isqrt(n)):
                continue
            C1,C2 = k.prod(B2,W1,W1),k.prod(B1,W2,W2)
            X1,X2 = k.mul(B1,A),k.mul(B2,A)
            H = k.sub(C1,X1)
            assert H==k.sub(C2,X2) and H and len(H)<=n
            assert k.gcd(k.mul(C1,C2),Q)==ONE
            assert k.gcd(C1,B1)==ONE==k.gcd(C2,B2)
            if q==2:
                assert not k.mod(H,(0,1,1))
            assert not k.wr(k.mul(C1,B2),k.mul(B1,C2))
            assert not k.mod(k.mul(B1,C1),B2)
            assert k.wr(B1,B2)
            break
        else:
            raise AssertionError("collision construction")
        # For unrelated cofactors test the common-prime filter with
        # logarithmic derivatives cleared before selecting auxiliaries.
        seen,shared = 0,0
        for _ in range(160):
            c1,c2 = k.random(rng,8,True),k.random(rng,8,True)
            if k.gcd(c1,k.prod(B1,k.der(c1)))!=ONE or k.gcd(c2,k.prod(B2,k.der(c2)))!=ONE:
                continue
            pred = k.wr(k.mul(c1,B2),k.mul(B1,c2))
            if not pred:
                assert not k.mod(k.mul(B1,c1),B2)
                continue
            for P in primes(k,3,2):
                if k.gcd(P,k.mul(c1,c2))!=ONE:
                    continue
                K1,K2 = (k.rootpoly(k.der(k.prod(B,P,c))) for B,c in ((B1,c1),(B2,c2)))
                z = k.gcd(K1,K2)
                assert not k.mod(pred,k.mul(z,z))
                seen += 1
                shared += z!=ONE
        assert shared>0
        pi = primes(k,2,1)[0]
        for beta in k.box(2):
            cols = []
            for j in range(4):
                f = monomial(j)
                cols.append(k.mod(k.sub(k.der(f),k.mul(beta,f)),pi))
            assert colrank(k,cols)==2
        print("LOGDER",q,"key A,J=1 n",n,"distinct denominators",
              encode(B1,q),encode(B2,q),"W1",encode(W1,q),"predicted shared",shared,"of",seen,
              "beta ranks",q*q)


def logbounds(x):
    # 2 atanh((x-1)/(x+1)) with a geometric majorant for the tail.
    assert x>=1
    w = (x-1)/(x+1)
    v = 2*sum(w**(2*j+1)/(2*j+1) for j in range(22))
    return v,v+2*w**45/(45*(1-w*w))


def check_buchstab():
    W,W3 = Rat(56715,100000),Rat(5645,10000)
    assert logbounds(1/W)[1]<W
    assert (1+logbounds(Rat(8,5))[1])<Rat(13,8)  # increasing through 2.6
    for t,w in [(Rat(11,5),Rat(54,100)),(Rat(12,5),Rat(557,1000)),
                (Rat(13,5),Rat(5655,10000))]:
        assert 1+logbounds(t-1)[1]<t*w
    a = Rat(16932,10000)
    assert 1+logbounds(Rat(2))[1]<a
    b = a+Rat(54,500)
    assert a<3*W3 and b<Rat(16,5)*W3 and b+W*Rat(4,5)<4*W3
    print("BUCHSTAB exact log majorants, W",W,"W3",W3,"strict")


def density(s,t,d):
    if t<2*d:
        return 1/s
    if s>3*d:
        w = Rat(5645,10000)
    elif 5*t<11*d:
        w = Rat(54,100)
    elif 5*t<12*d:
        w = Rat(557,1000)
    elif 5*t<13*d:
        w = Rat(5655,10000)
    else:
        w = Rat(56715,100000)
    return max(1/s,w/d)


def highmargins(l,e,a,b):
    return 2*a+3*l-2,4*a+3*l-3,9*a+2*l-5,1-3*b+2*l


def ceil_rat(x):
    return -(-x.numerator//x.denominator)


def decimals(x,n):
    return f"{x//10**n}.{x%10**n:0{n}d}"


def check_price():
    check_buchstab()
    N,k = 7200,256
    lo,hi = N//3,12*N//25
    cuts = (2400,2424,2448,2484,2520,2556,2592,2628,2664,2699)
    weights = (1334,588,313,188,124,77,46,26,21)
    G = defaultdict(int)
    for x,y,w in zip(cuts,cuts[1:],weights):
        assert Rat(y,N)<Rat(3,8)
        for i in range(x,y):
            G[i] = Rat(w,100)
    # (d_i) is affine. Both endpoints are checked in every cell.
    # Directly sum all layers once per distinct (A,H) pair.
    cache = {}
    goals = {0:(332326,605589535818383704,397333503283433615),
             5:(109604,110821389455989094,86655876002458286),
             7:(164277,203606917287193280,145605276783220108),
             11:(220373,318816713988110095,217253641524055380),
             13:(236484,355631787318392364,240155363025935021)}
    total = {p:[0]*5 for p in goals}
    triples,reflected,diag = 0,0,0
    X = [Rat(i,N) for i in range(hi+1)]
    third = Rat(1,3)
    for i in range(lo,hi):
        l,e = X[i],X[i+1]
        A = 1-2*e
        for j in range(i,hi):
            a,b = X[j],X[j+1]
            if j>4*(i+1)-N:
                t = (max(Rat(1,4),(1-a)/2)+min((1+l)/4,1-2*e))/2
                assert t>Rat(1,4) and 2*t>1-a and t+2*e<1 and 4*t<1+l
                triples += 1
                continue
            if l>=Rat(35,100) and min(highmargins(l,e,a,b))>0:
                reflected += 1
                continue
            diag += i==j
            B = 1-2*b
            H = min(k*A/(6*k+2),B)
            key = (A,H)
            if key not in cache:
                D = H/k
                layers = [A-2*H-2*h*D for h in range(1,k+1)]
                assert min(layers)>0 and max(layers)<A and layers[0]==max(layers)
                assert all(z+2*(e+H+h*D)==1 for h,z in enumerate(layers,1))
                denom = D*sum(layers)
                assert denom==H*(A-(3+Rat(1,k))*H)
                cache[key] = layers[0],denom
            d1,den = cache[key]
            assert H<=B and A+2*e==1 and B+2*b==1
            assert 4*A<1+l and 4*B<1+a and e+2*H<=Rat(49,100)
            W = Rat(5645,10000) if 1-b>3*d1 else Rat(56715,100000)
            assert d1<=W*(1-b)
            price = density(a,b,A)*density(l,e,B)*W/den
            fac = price*(2-int(i==j))/(4*N*N)
            orig,tuned = 0,0
            for x,y in product((l,e),(a,b)):
                orig += abs(x*y-(x+y-2*third))
                tuned += abs(x*y-Rat(93,100)*(x+y-2*third)-G[i]*(y-third)-G[j]*(x-third))
            orig *= fac
            tuned *= fac
            c0,c1 = ceil_rat(orig*10**18),ceil_rat(tuned*10**18)
            zz = tuned*10**23
            c2,c3 = zz.numerator//zz.denominator,ceil_rat(zz)
            for p,r in total.items():
                if p and p*(j+1)-(p-2)*i<N:
                    continue
                r[0] += 1
                r[1] += c0
                r[2] += c1
                r[3] += c2
                r[4] += c3
    assert total[0][0]+triples+reflected==(hi-lo)*(hi-lo+1)//2
    assert (triples,reflected,diag,len(cache))==(138601,87169,873,873)
    print("GRID",N,k,"triple",triples,"reflection",reflected,"paid diagonal",diag,
          "distinct layer vectors",len(cache))
    for p,(count,a,b,l,h) in total.items():
        assert (count,a,b)==goals[p]
        assert l<=h<=b*10**5 and h-l<=count
        assert 5*b<2*10**18
        print("PRICE",p or "all","cells",count,"ceil18",decimals(a,18),decimals(b,18),
              "tuned sum bracket",decimals(l,23),decimals(h,23))


def cartier(k,x):
    return trim([k.root[a] for a in x[k.p-1::k.p]])


def polynomial_det(k,mat):
    # Fraction-free elimination over k[T].
    a = [list(r) for r in mat]
    u,flip = ONE,False
    for i in range(len(a)-1):
        h = next(h for h in range(i,len(a)) if a[h][i])
        if i!=h:
            a[h],a[i] = a[i],a[h]
            flip = not flip
        for r in range(i+1,len(a)):
            for j in range(i+1,len(a)):
                a[r][j] = k.quo(k.sub(k.mul(a[r][j],a[i][i]),k.mul(a[r][i],a[i][j])),u)
        u = a[i][i]
    return k.minus(a[-1][-1]) if flip else a[-1][-1]


def check_lattice():
    rng = Random(307)
    for q in (3,5,7,9,11,13,25,27,49):
        k = Field(q)
        p = k.p
        got,rank_tests = 0,0
        for B in (primes(k,2,1)[0],k.prod(T,*primes(k,2,2))):
            b = len(B)-1
            for c in [Z,ONE,k.random(rng,b),k.random(rng,b)]:
                def residue(x,c=c):
                    return k.mod(k.sub(k.der(x),k.mul(c,x)),B)
                cols = []
                basis = {}
                for i in range(p*b+p):
                    z = residue(monomial(i))
                    v = solve(k,cols,k.minus(z))
                    if v is not None and i%p not in basis:
                        basis[i%p] = v+ONE
                    cols.append(z)
                    if len(basis)==p:
                        break
                U = [basis[i] for i in range(p)]
                assert colrank(k,cols)==b and not any(map(residue,U))
                assert sum((len(u)-1)//p for u in U)==b
                M = [[trim([k.root[v] for v in u[j::p]]) for j in range(p)] for u in U]
                assert polynomial_det(k,M)==B
                cstar = k.mod(k.sub(k.mul(k.der(k.der(B)),k.invmod(k.der(B),B)),c),B)
                mult = k.power(B,p-2)
                # Find the dual monics by linear equations, without
                # constructing a second least basis or inverting M.
                UW = [k.mul(u,mult) for u in U]
                width = 4*b+2*p+10
                forms = []
                for h in range(2*b+p):
                    forms.append(trim([y for u in UW for y in coords(
                        cartier(k,k.mul(u,monomial(h))),width)]))
                for i,u in enumerate(U):
                    rhs = k.mul(monomial(i*width),B)
                    roots = solve(k,forms,rhs)
                    assert roots is not None
                    v = trim([k.fr[t] for t in roots])
                    assert v[-1]==1 and len(u)+len(v)==2*b+p+1
                    assert not residue(v,cstar)
                    for j,w in enumerate(UW):
                        assert cartier(k,k.mul(w,v))==(B if i==j else Z)
                    got += 1
            # Every terminal congruence class of D0-J, especially -1.
            M0 = k.power((1,1),2)
            assert k.gcd(M0,B)==ONE
            I = k.power(M0,p)
            assert not k.der(I)
            for h in range(p):
                J = len(I)-1+h
                D0 = 5*p
                free = 2*b+D0-J
                columns = [cartier(k,k.prod(mult,I,monomial(j))) for j in range(free)]
                r0 = colrank(k,columns)
                assert r0==b+(D0-J)//p
                assert free-r0==b+D0-J-(D0-J)//p
                rank_tests += 1
        print("CARTIER",q,"p",p,"dual monics",got,"rank tests",rank_tests)


def hankel_check(k,w,l,h):
    assert len(w)==l+h-1
    cols = [w[i:i+l] for i in range(h)]
    r = rank(k,cols)
    if r==min(l,h):
        return r
    for e in range(h):
        relation = solve(k,cols[:e],cols[e])
        if relation is not None:
            break
    assert e<=r and rank(k,[v[:e] for v in cols[:e]])==e
    ext = list(w[:e])
    for t in range(e,len(w)):
        ext.append(k.sum(k.m[v][x] for v,x in zip(relation,ext[t-e:t])))
    j = next((j for j,t in enumerate(w) if t!=ext[j]),len(w))
    assert j>=l+e and len(w)-j<=r-e
    return r


def check_hankel():
    rng = Random(4863)
    for q in (3,5,7,9,11,13,25,27,49):
        k = Field(q)
        l,h = (3,4) if q<=5 else (2,3) if q<=9 else (2,2)
        cnt = Counter(hankel_check(k,w,l,h) for w in gen_vectors(q,l+h-1))
        for r in range(min(l,h)):
            assert sum(cnt[s] for s in range(r+1))==q**(2*r)
        for _ in range(120):
            l,h = rng.randrange(5,13),rng.randrange(5,13)
            e,f = rng.randrange(3),rng.randrange(3)
            w = list(k.random(rng,e,True)[:e])
            coeff = [rng.randrange(q) for _ in range(e)]
            for i in range(e,l+h-1):
                w.append(k.sum(k.m[v][x] for v,x in zip(coeff,w[i-e:i])))
            for i in range(f):
                w[-1-i] = rng.randrange(q)
            assert hankel_check(k,tuple(w),l,h)<=e+f
        # A terminal functional can involve several nonzero entries.
        # Test all pairs of highest two digits. The least active index
        # gives direct isolation after the shift by j-m0.
        x = (1,1,1,1)
        multi = 0
        for z in gen_vectors(q,2):
            if z==(0,0):
                continue
            functional = (0,)*7+z
            j = next(i for i,a in enumerate(functional) if a)
            v = k.mul(x,monomial(j-3))
            assert k.sum(k.m[a][b] for a,b in zip(functional,v))==functional[j]
            multi += int(z[0]!=0 and z[1]!=0)
        print("HANKEL",q,"exhaustive",dict(sorted(cnt.items())),"rectangles",120,
              "terminal pairs",multi)


def check_odd_shift():
    rng = Random(7111)
    for q in (3,5,7,9,25,27,49):
        k = Field(q)
        p = k.p
        # Three distinct linear slots. Use a separate quadratic prime for Q.
        B,D,R = T,(1,1),(2,1)
        Q = k.power(primes(k,2,1)[0],2)
        G = k.prod(B,D,k.power(R,p-1))
        lam = q-1
        m = (len(G)-1)+p*len(Q)+3
        ok,zeros = 0,0
        for _ in range(3):
            C = k.random(rng,m,True)
            while k.gcd(C,k.mul(G,Q))!=ONE:
                C = k.random(rng,m,True)
            K = k.wr(k.mul(B,D),k.mul(C,R))
            assert K and k.wr(G,C)==k.mul(k.power(R,p-2),K)
            rho = set()
            for j in range(12):
                t = k.random(rng,2)
                C1 = k.add(C,k.scale(k.mul(G,k.power(k.mul(Q,t),p)),lam))
                assert C1[m-2:]==C[m-2:] and k.mod(C1,Q)==k.mod(C,Q)
                assert k.wr(G,C1)==k.wr(G,C)
                r = resultant(k,C1,K)
                z = k.pow(r,(q-1)//2)
                sign = k.mu(C1)
                if z:
                    assert sign and z in (1,k.neg[1])
                    rho.add(sign*(1 if z==1 else -1))
                    ok += 1
                else:
                    assert not sign
                    zeros += 1
            assert len(rho)<=1
        # Residue p-th roots are generally not coefficientwise roots.
        pi = primes(k,2,1)[0]
        out = k.power(T,q*q//p,pi)
        assert out!=T and k.power(out,p,pi)==T
        assert k.power(out,(q*q-1)//2,pi)==k.power(T,(q*q-1)//2,pi)
        print("ODD_SHIFT",q,"p",p,"sign comparisons",ok,"zeros",zeros,
              "residue root of T",out)


def dot(k,u,v):
    return k.sum(k.m[a][b] for a,b in zip(u,v))


def shifted_matrix(k,xi,M,S,c):
    seq = [dot(k,xi,(0,)*i+M) for i in range(S+k.p*(c-1))]
    return [[seq[i+k.p*j] for j in range(c)] for i in range(S)]


def check_projection():
    rng = Random(11839)
    for q in (2,3,4,5,7,8,9,25,27):
        k = Field(q)
        p = k.p
        Q = k.power(T,3)
        mult = k.power(Q,p-1)
        low,high,spans = 0,0,0
        for j in ([1,2] if q<=9 else [1]):
            # L_j = product_{i<=j} (T^(q^i)-T) with multiplicity.
            L = k.prod(*(k.sub(monomial(q**i),T) for i in range(1,j+1)))
            I = k.power(L,p)
            J = k.mul(mult,I)
            lcm = k.quo(J,k.gcd(mult,I))
            assert k.mod(k.mul(Q,lcm),k.mul(Q,J)) and not k.mod(k.mul(Q,J),k.power(k.mul(Q,L),p))
            S,c,h = len(I)+p+2,j+5,p*(j+1)
            degJ = len(J)-1
            pi = primes(k,j+1,1)[0]
            for rem in range(1,p+1):
                n = (len(mult)-1)+S+p*(c-1)+rem
                # A nonzero sieve character supported on a prime of
                # degree j+1 must have rank > j.
                for a in range(j+1):
                    xi = [coef(k.mod(monomial(i),pi),a) for i in range(n)]
                    assert rank(k,shifted_matrix(k,xi,mult,S,c))>j
                    high += 1
                # Use a residue functional at (T+t)^p and a terminal one.
                for t in (0,1,q-1):
                    B = k.power((t,1),p)
                    xi = [coef(k.mod(monomial(i),B),p-1) for i in range(n)]
                    assert rank(k,shifted_matrix(k,xi,mult,S,c))<=1
                    assert all(not dot(k,xi,(0,)*i+J) for i in range(n-h-degJ))
                    low += 1
                # Multiply a column dependence to I. The consecutive
                # translates overlap and cover every required position.
                for d in [1,j]:
                    A = k.random(rng,d,True)
                    Ap = k.power(A,p)
                    assert not k.mod(I,Ap)
                    for z in range(c-j):
                        width = S-(len(I)-1)
                        assert width>=p
                        assert (len(k.quo(I,Ap))-1)+width<=S
                    assert n-h-degJ<=p*(c-j-1)+width
                    spans += 1
        # Actual rank-halving with powers and disjoint slots.
        P1,P2 = primes(k,3,2)
        for pow0 in ([1,2,6] if p==3 else [1,p-1]):
            s = 3*pow0
            A,B = k.power(P1,pow0),k.power(P2,pow0)
            for S in (2*s,2*s+5):
                cols = [k.mul(C,monomial(i)) for C in (A,B) for i in range(S-s)]
                assert colrank(k,cols)==S
                xi = k.random(rng,len(mult)-1+S+p*7)
                r = rank(k,shifted_matrix(k,xi,mult,S,7))
                rr = sum(rank(k,shifted_matrix(k,xi,k.mul(mult,C),S-s,7)) for C in (A,B))
                assert rr>=r
        print("PROJECTION",q,"p",p,"low",low,"high",high,"spans",spans,
              "lcm shortcut fails, product exact")


def check_cubic():
    rng = Random(37099)
    for q in (3,9,27):
        k = Field(q)
        E,D,P = primes(k,2,3)
        L,Q = T,k.power((1,1),3)
        J = k.power(L,3)
        B = k.mul(E,D)
        M = k.prod(D,P,P,Q,Q)
        lam = q-1
        # A nonzero constant z changes degree 17. At cofactor degree
        # 18 and a=1 no such z is permitted. At degree 19 exactly V_1 fits.
        assert len(k.prod(E,Q,M))-1==17
        assert [((n-2)-1-6-9+2)//3 for n in (18,19)]==[0,1]
        C0 = k.random(rng,19,True)
        roots = {k.power(t,3,J) for t in k.box(1)}
        assert len(roots)==q
        unit_classes = defaultdict(list)
        for c in k.box(3):
            if k.mod(c,L):
                unit_classes[k.scale(c,k.inv[c[0]])].append(c)
        assert len(unit_classes)==q*q and all(len(g)==q-1 for g in unit_classes.values())
        eligible,changed,ambiguous = 0,0,0
        invB = k.invmod(B,J)
        for x in k.box(3):
            C = k.add(C0,k.scale(k.prod(E,Q,x),lam))
            U = k.mul(C,P)
            K = k.wr(B,U)
            ok = not k.mod(K,J)
            assert ok==(k.mod(k.mul(U,invB),J) in roots)
            if not ok:
                continue
            eligible += 1
            for z in k.box(1):
                xx = k.add(x,k.mul(M,k.power(z,3)))
                C1 = k.add(C0,k.scale(k.prod(E,Q,xx),lam))
                U1 = k.mul(C1,P)
                assert k.wr(B,U1)==K
                assert k.sub(U1,U)==k.scale(k.mul(B,k.power(k.prod(P,Q,z),3)),lam)
                assert k.mod(C,Q)==k.mod(C1,Q) and C[18:]==C1[18:]
                changed += bool(k.mod(C,L))!=bool(k.mod(C1,L))
        for u in k.box(3):
            # Supports of different cube lines are disjoint on units
            # and highly overlapping at the zero class.
            if k.mod(u,L):
                assert len(unit_classes[k.scale(u,k.inv[u[0]])])==q-1
            elif not u:
                ambiguous = len(unit_classes)
        assert eligible*q*q==q**3 and changed==2*(q-1) and ambiguous==q*q
        # The ambient projection ranks survive every frequency modulo L^3.
        L6 = k.power(L,6)
        base = k.mul(k.mul(Q,Q),L6)
        x = k.random(rng,28,True)
        for w in [k.random(rng,3) for _ in range(11)]:
            for F,s in ((base,8),(k.mul(base,D),5)):
                assert shifted_matrix(k,x,F,s,3)==shifted_matrix(k,k.add(x,w),F,s,3)
        # C6. Make H an actual p-th power up to a constant.
        A = k.power((1,1),3)
        H = k.power((2,1),3)
        Jmark = ONE
        C = k.add(k.scale(k.mul(E,A),lam),H)
        K0 = k.wr(B,k.mul(C,P))
        F1 = k.add(k.wr(k.mul(Jmark,D),k.mul(C,P)),
                   k.wr(B,k.scale(k.mul(A,P),lam)))
        F2 = k.wr(k.mul(Jmark,D),k.scale(k.mul(A,P),lam))
        slope = k.prod(D,P,H)
        assert not k.der(H) and k.gcd(slope,L)==ONE
        oks = Counter()
        for t in k.box(2):
            new = k.wr(k.mul(k.add(E,t),D),k.mul(k.add(C,k.scale(k.mul(A,t),lam)),P))
            rhs = k.sub(k.add(K0,k.add(k.mul(F1,t),k.prod(F2,t,t))),k.mul(slope,k.der(t)))
            assert new==rhs
            if not k.mod(new,L):
                oks[k.mod(t,L)] += 1
        assert len(oks)==q and set(oks.values())=={1}
        # Exact Gauss norm via integer counts of 1, zeta_3, zeta_3^2.
        gauss = Counter()
        for _ in range(32):
            s = 3 if q<=9 else 2
            w = [rng.randrange(q) for _ in range(2*s-1)]
            lin = [rng.randrange(q) for _ in range(s)]
            if _%4==0:
                w = [1]*(2*s-1)
            r = rank(k,[w[i:i+s] for i in range(s)])
            hist = [0]*3
            for z in gen_vectors(q,s):
                t = dot(k,w,k.mul(trim(z),trim(z)))
                hist[k.tr[k.a[t][dot(k,lin,z)]]] += 1
            a,b,c = hist
            norm = (a-c)**2+(b-c)**2-(a-c)*(b-c)
            assert norm in (0,q**(2*s-r))
            gauss[r] += 1
        print("CUBIC",q,"mean w=1 on",q**3,"mask flips",changed,"unit classes",ambiguous,
              "C6 jets",q*q,"Gauss by rank",dict(sorted(gauss.items())))


def check_constant():
    # Between two roughness cuts an exterior prime may occur as a
    # tested prime. The surviving cofactor can then be a constant unit.
    for q in (2,4,8):
        k = Field(q)
        E = (1,1,1) if q==2 else T
        n,lam,Q = 26,q-1,k.power((1,1),2)
        H = ((0,1,1) if q==2 else
             k.add(monomial(n,k.subt[1][lam]),(lam,)))
        if q>2:
            # Replacing the constant by 1 would make Y(1)=0 on
            # this whole row. Test that obstruction separately.
            Hbad = k.add(monomial(n,k.subt[1][lam]),ONE)
            assert not k.mod(k.add(k.scale(monomial(n),lam),Hbad),(1,1))
        assert k.irred(E) and k.gcd(E,H)==ONE
        D,R = primes(k,3,2)
        P = k.mul(D,R)
        m = n-(len(E)-1)
        for t in k.box(6):
            A0 = k.add(monomial(m),k.mul(Q,t))
            C0 = k.add(k.scale(k.mul(E,A0),lam),H)
            if k.gcd(k.mul(k.mul(P,E),Q),C0)==ONE:
                break
        assert k.gcd(k.mul(k.mul(P,E),Q),C0)==ONE
        assert k.gcd(k.mul(E,A0),Q)==ONE
        K0 = k.rootpoly(k.der(k.prod(E,P,C0)))
        assert k.gcd(k.mul(E,P),K0)==ONE
        pi = T if q==2 else (2,1)
        L = k.mul(E,pi)
        bad = Counter()
        for w in k.box(len(L)-1):
            A = k.add(A0,k.mul(P,k.power(k.mul(Q,w),2)))
            X = k.mul(E,A)
            C = k.add(k.scale(X,lam),H)
            assert k.mod(X,Q)==k.mod(k.mul(E,A0),Q) and C[n-2:]==C0[n-2:]
            assert k.rootpoly(k.der(k.prod(E,P,C)))==K0
            assert k.mod(C,E)==k.mod(H,E) and k.mod(C,E)
            if not k.mod(C,pi):
                bad[k.mod(w,pi)] += 1
            if q==2:
                assert bool(k.mod(C,pi))==bool(k.mod(A,pi))
        assert len(bad)==1 and list(bad.values())==[q**(len(E)-1)]
        print("CONSTANT",q,"exterior degree",len(E)-1,"zero bad roots",
              "active roots",len(bad),"lifts per active root",sum(bad.values()))


def check_syzygy():
    rng = Random(295514)
    for q in (3,9,27):
        k = Field(q)
        def gc(x):
            return k.gcd(x[0],k.gcd(x[1],x[2]))
        def height(x):
            return max(map(len,x))-1
        def ranks(x):
            M = height(x)
            assert gc(x)==ONE
            ranks = []
            for t in range(1,M+3):
                columns = [k.mul(a,monomial(i)) for a in x for i in range(t)]
                ranks.append(colrank(k,columns))
            r1 = next(j for j,r in enumerate(ranks) if r<3*(j+1))
            r2 = M-r1
            assert 0<=r1<=r2
            for t,r in enumerate(ranks,1):
                assert 3*t-r==max(0,t-r1)+max(0,t-r2)
                if t>=r2:
                    assert r==M+t
            return r1,r2
        trial = Counter()
        for M in range(7):
            for _ in range(18):
                x = (k.random(rng,M,True),k.random(rng,M+1),k.random(rng,M+1))
                g = gc(x)
                trial[ranks(tuple(k.quo(a,g) for a in x))] += 1
            trial[ranks((monomial(M),ONE,Z))] += 1
        divisor_tests = 0
        # Produce independent pairs, then introduce a known common
        # repeated factor into their cross product.
        for i,j in product(range(4),repeat=2):
            while True:
                y = [k.random(rng,i+1) for _ in range(3)]
                z = [k.random(rng,j+1) for _ in range(3)]
                P = [k.sub(k.mul(y[b],z[c]),k.mul(y[c],z[b]))
                     for b,c in [(1,2),(2,0),(0,1)]]
                if gc(P)==ONE and height(P)==i+j:
                    break
            assert ranks(P)==(min(i,j),max(i,j))
            for h in (ONE,T,k.power(T,2),k.prod(T,T,(1,1)),
                      k.prod(T,T,(1,1),(2,1))):
                cross = [k.mul(h,u) for u in P]
                g = gc(cross)
                assert g==h
                U = [k.quo(u,g) for u in cross]
                assert gc(U)==ONE and height(U)==i+j
                assert all(not k.add(k.add(k.mul(U[0],v[0]),k.mul(U[1],v[1])),
                                     k.mul(U[2],v[2])) for v in (y,z))
                normals = {tuple(k.scale(u,t) for u in U) for t in range(1,q)}
                assert len(normals)==q-1 and all(gc(x)==ONE for x in normals)
                divisors = [ONE]
                for f in distinct(k,g):
                    factors = [ONE]
                    while not k.mod(g,k.mul(factors[-1],f)):
                        factors.append(k.mul(factors[-1],f))
                    divisors = [k.mul(a,b) for a in divisors for b in factors]
                assert len(set(divisors))==len(divisors)
                for M0 in range(height(cross)+2):
                    cnt = sum(k.mu(v) for u in divisors for v in divisors
                              if len(u)-1==height(cross)-M0 and not k.mod(g,k.mul(u,v)))
                    assert cnt*(q-1)==sum(height(x)==M0 for x in normals)
                    divisor_tests += 1
        print("SYZYGY",q,"primitive triples",sum(trial.values()),"degree pairs",len(trial),
              "independent pairs",16,"two-divisor normal tests",divisor_tests)


def vertices(fs):
    # All vertices of an intersection of closed affine half-planes.
    abc = [(f(Rat(1),Rat(0))-f(Rat(0),Rat(0)),
            f(Rat(0),Rat(1))-f(Rat(0),Rat(0)),f(Rat(0),Rat(0))) for f in fs]
    out = set()
    for (a,b,c),(d,e,f) in combinations(abc,2):
        det0 = a*e-d*b
        if det0:
            x,y = (b*f-c*e)/det0,(c*d-f*a)/det0
            if all(g(x,y)>=0 for g in fs):
                out.add((x,y))
    return out


def check_regions():
    low,V,top = Rat(37,100),Rat(4735,10000),Rat(51,100)
    half = Rat(1,2)
    strip = Rat(255,1000)
    assert 4*strip>1 and 1-strip-2*low==Rat(5,1000)
    assert 1-3*strip>0 and 1-2*Rat(2,5)-Rat(1,100)>0
    L = vertices([lambda u,v:u-low,lambda u,v:v-u,lambda u,v:V-v])
    sg = min(1-2*v for u,v in L),min(2-5*v+u for u,v in L),min(1-u-v for u,v in L)
    assert sg==(Rat(53,1000),Rat(25,10000),Rat(53,1000))
    base = [lambda u,v:u-low,lambda u,v:v-u,lambda u,v:v-V,lambda u,v:top-v]
    R = vertices(base)
    rm = tuple(min(highmargins(u,u,v,v)[i] for u,v in R) for i in range(4))
    assert rm==(Rat(57,1000),Rat(4,1000),Rat(15,10000),Rat(21,100))
    allR = set()
    checks = []
    for b in (1,-1):
        for g in (1,-1):
            P = vertices(base+[lambda u,v:b*(1-u-v),lambda u,v:g*(2*v-1)])
            allR |= P
            for u,v in P:
                m,r,c,D = 1-u-v,1-v,1-u,v-u
                w = max(D,2*m-D)+Rat(1,100000)
                checks += [c-3*w,w-m,c-w-m-r/2,r-m,w-D,w-(2*m-D)]
                for a in [w,c/2]:
                    if b==1:
                        checks += [c-a,a-(2*m-D),r+c-3*m-2*a]
                    else:
                        checks += [c-a-4*m,a+D-4*m]
    assert R<=allR and min(checks)==Rat(1,100000)
    assert min(highmargins(Rat(365,1000),half,Rat(48,100),top))>0
    assert 1-2*Rat(365,1000)>Rat(265,1000) and 4*Rat(265,1000)<1+Rat(24,100)
    assert 4*Rat(251,1000)<1+Rat(1,100) and Rat(251,1000)+2*Rat(28,100)<1
    assert (1-2*Rat(2699,7200))>Rat(1,4)
    # Endpoints of the wider cubic range, with m=1.
    for D in (Rat(49,100),Rat(1,2),Rat(2,3)-Rat(1,10**8),Rat(2,3)):
        s = (2-3*D)/30
        a = half-s
        ell = D-half+2*s
        S = s+2*a
        assert (1-S,a+ell-D,a-3*ell,S-6*ell,D-2*ell)==(
            s,s,23*s,47*s,Rat(1,3)+6*s)
        assert ell>=Rat(25,1000) and a+3*ell<=1 and s>=0
    # Normalized m=1. Stress S2 at the triangular vertices for fixed p.
    # Each tested inequality is affine in (u,Delta).
    count = 0
    for p in (5,7,11,13,17,29,101,1009,1000003):
        for delta in (Rat(1,10**6),Rat(1,10**24)):
            r = Rat(1,p-1)
            s = delta/(10**5*p*p)
            for D in [r-s,r,(1-delta)/3]:
                for u in [Rat(0),1-3*D-delta]:
                    b = D+u+s
                    rR = r-s
                    D0 = 1+rR-s
                    tau = D-r+delta/(1000*p)
                    G = tau/(p-3)+delta/(1000*p*p)
                    z = D+delta/4
                    a,x,h = D0/p,D0-z,2*b+z
                    t = (p*tau/(p-3)+p*G)/2
                    assert tau>max(0,D-rR) and 1-s-(p-1)*rR>0
                    assert p*tau/(p-3)<t<p*G<b
                    assert z>max(p*G,a+tau,a+G)
                    assert min(x,h)>b+2*a+tau and b>tau and D0/2-2*a>tau
                    assert D0>3*a+3*tau+2*(a+tau)/p and D0>2*(a+G)
                    assert t*(1-Rat(3,p))>tau and z>tau+3*t/p
                    count += 1
    print("REGIONS",len(allR),"vertices R x 10^4",[int(r*10**4) for r in rm],
          "other x 10^4",[int(s*10**4) for s in sg],"min peel",min(checks),
          "S2 stress",count)


def check_length():
    delta,sigma,theta = Rat(1,10**6),Rat(1,10**9),Rat(1,10**14)
    assert theta<sigma/10**4 and theta==sigma/10**5
    # Upper envelope for kappa, gamma and omega when used as small
    # additive lengths. Comparisons with each other use exponents below.
    e = Rat(1,10**1000)
    for case in (1,2):
        for D in (Rat(0),Rat(4735,10000) if case==1 else delta/64):
            m = (Rat(53,1000)+D) if case==1 else Rat(5,1000)
            s,r = (delta/4,D+delta/8) if case==1 else (delta/8,delta/16)
            S = s+r
            assert Rat(1,10**18)<r/10**9<s
            assert r-D>Rat(1,10**8)
            assert min(m,m-S,(m-S-2*e)/2,s)>sigma
            assert (m+r-s-2*e)/2>Rat(1,10**8)
            assert min((r-D)/2,Rat(1,10**18))>10*e
            assert S>20*Rat(1,10**500)
    assert 42*theta+12*theta+2*sigma/1000<sigma/2
    assert 6*theta<sigma/2
    assert sigma/2-theta>sigma/20+3*theta+2*sigma/1000+sigma/1000
    assert 500*Rat(1,10**500)+30*e<Rat(1,10**6)
    assert 20*e+e<1 and 4*e<1 and 3*e<Rat(1,10**18)
    # For 0<k<=10^-1000, 10^c k^b <= 10^(c-1000*b).
    assert 10000>10 and 10000>4 and 10**6>=10000
    assert 2*10**500//3>10**6+1 and 9**6<10**1000
    assert 3**18<10**12 and 2**40<10**13 and 2**20<10**7
    assert 2*logbounds(Rat(2))[1]<3*Rat(3,4)
    assert 10**40*16*2**16*e**(200-10*(16+2))<Rat(1,2)
    assert 4*(2**4)*10**100*e**100<1
    # Principal sieve, full-type truncations, and class strip / translation.
    terms = [(640,2),(44,300),(50,10**6-2300),(51,5000-2300)]
    residual = [c-1000*(a-1) for c,a in terms]
    assert max(residual)==-360 and len(terms)<10
    # Ceilings, nonzero shortened boxes and top loss, all residue classes.
    corners = 0
    for p in (2,3,5,7,11,13):
        for m in range(333,333+2*p):
            for f,a,S in product((0,1,4,10),(0,1,6),(17,18,25)):
                c = (m-a-p*f-S+p-1)//p
                assert S+p*(c-1)<m-a-p*f<=S+p*c
                if p==2:
                    b,h = 13,4
                    e0 = b+S+f+c-h
                    assert 2*b+S+m-2*(e0-1)>=a+2*h+1
                corners += 1
    print("LENGTH",corners,"rounded fits, slots 10^9, T0=theta n, log10 upper",
          residual,"for four terms divided by kappa")


def partitions(n,h=1):
    if not n:
        yield ()
        return
    for a in range(h,n+1):
        for x in partitions(n-a,a):
            yield (a,)+x


def labelled(x):
    n = sum(x)
    mu = (-1)**len(x)
    subs = [(0,1)]
    for w in x:
        subs += [(s+w,-t) for s,t in subs]
    assert len(subs)==2**len(x)
    N2 = sum(2 if s*2<n else 1 for s,t in subs if 0<s and 2*s<=n)
    assert N2==2**len(x)-2 and sum(t for s,t in subs)==0
    assert sum(s*t*mu for s,t in subs)==n*int(len(x)==1)
    # Complementation has to take the closed boundary 49/100.
    for w in (0,1):
        high = sum((s if w else 1)*mu*t for s,t in subs if 100*s>=51*n)
        low = sum((n-s if w else 1)*t for s,t in subs if 100*s<=49*n)
        assert high==low
    if len(x)<=5:
        assert 6*int(len(x)==1)==4-2*mu-N2+12*int(len(x)==4)+24*int(len(x)==5)
    if 1000*min(x)>=255*n:
        assert len(x)<=3 and 6*int(len(x)==1)==4-2*mu-N2
    if 4*min(x)>n and mu==-1:
        marks = [s for s,t in subs if 24*n<=100*s<=50*n]
        assert sorted(marks)==([] if len(x)==1 else sorted(x))
        assert not sum(3*s-n for s in marks)
    return int(any(2*s==n for s,t in subs))


def check_labels():
    total,ties = 0,0
    for n in range(1,26):
        for x in partitions(n):
            if len(x)<=9:
                ties += labelled(x)
                total += 1
    n = 2000
    endpoints = (0,1,20,480,500,510,740,800,947,960,980,1000,1020)
    exact = 0
    for i,j in product(endpoints,endpoints):
        if i+j<=n:
            x = tuple(t for t in (i,j,n-i-j) if t)
            ties += labelled(x)
            exact += 1
    for c in [Rat(1),Rat(93,100)]:
        assert c/3+c/3-2*c/3==0
        # Signed coefficients of a pointed union for arbitrary labelled parts.
        for x in [(1,),(1,1),(1,2,3),(2,2,2,2),(1,2,1,3,2)]:
            s = 0
            for f in product((0,1,2,3),repeat=len(x)):
                if f.count(3)>1:
                    continue
                v = Rat(x[f.index(3)],1000) if 3 in f else c
                s += v*(-1)**sum(t in (0,1) for t in f)
            assert s==(-1)**len(x)*(c-Rat(sum(x),1000))
    print("LABELS partitions",total,"endpoints",exact,"half ties",ties,
          "two slopes, complement, pointed expansion and origin")


def check_recurrence():
    n = 105
    for y in (1,2,3,4,7,11,20):
        A,p,b = [Rat(1)],[Rat(1)],[Rat(1)]
        for j in range(1,n+1):
            A.append(sum(A[max(0,j-y):])/j)
            p.append(Rat(sum(p[:max(0,j-y)]),j))
            b.append(-Rat(A[j-y-1],j) if j>y else Rat(0))
            assert A[j]==sum(b)
            assert sum(x*z for x,z in zip(p,b[::-1]))==0
            assert b[j]<=0 and 0<=p[j]<=Rat(1,y)
        assert p[y]==0 and p[y+1]==Rat(1,y+1)
        for h in range(2,n//y):
            old = p[(h-1)*y:h*y+1]
            new = p[h*y:(h+1)*y+1]
            assert h*(max(new)-min(new))<=max(old)-min(old)
        for H,k in [(13,4),(18,7),(19,16)]:
            D = Rat(H,k)
            I = []
            for i in range(1,k+1):
                g = [min(Rat(1),max(Rat(0),i-j/D)) for j in range(H+1)]
                row = [sum(b[j]*g[t+j] for j in range(H+1-t)) for t in range(H+1)]
                assert min(row)>=0 and sum(a*z for a,z in zip(p,row))==1
                I.append(row)
            for t in range(H+1):
                assert sum(row[t] for row in I)==sum(A[:H-t])/D
            # At a fixed minimum the active terms of a layer square
            # form a suffix because the d_i decrease.
            f = [Rat(i,k*(k+1)//2) for i in range(k,0,-1)]
            for start in range(k):
                v = sum(p[t]*sum(f[i]*I[i][t] for i in range(start,k))**2 for t in range(H+1))
                assert v<=sum(A[:H])/D*sum(a*a for a in f[start:])
    print("LISTS strict y and weak y-1, reciprocal, oscillation, 21 layered squares")


def trace_coeff(k,x,M):
    return k.tr[coef(k.mod(x,M),len(M)-2)]


def check_completion():
    rng = Random(11463)
    for q in (2,3,4,5,7,8,9,25,27):
        k = Field(q)
        checked = 0
        # Unit CRT with H sharing a prime of Q. Sample nonreduced
        # moduli of larger depth, including a non-split residue prime.
        pi = primes(k,2,1)[0]
        for e in (2,3,11):
            Q = k.power(pi,e)
            M0 = k.prod(T,(1,1))
            M = k.mul(Q,M0)
            r = len(M)-1
            H = k.power(pi,k.p)
            target,m = crt(k,[(H,M0),(k.add((q-1,),H),Q)])
            assert m==M and k.gcd(target,M)==ONE
            # The finite bilinear pairing is perfect even for Q=pi^e.
            coeffs = [coef(k.mod(monomial(i),M),r-1) for i in range(2*r-1)]
            assert rank(k,[coeffs[i:i+r] for i in range(r)])==r
            for a,h in ((1,1),(2,1),(1,2),(2,2),(0,2)):
                j = r+a-h
                J = k.mul(k.random(rng,a,True),monomial(j-a))
                for extra in (Z,ONE,monomial(r-h-1),monomial(r-h),
                              monomial(r-1),k.random(rng,r)):
                    x = k.mod(k.add(J,extra),M)
                    b = k.sub(x,J)
                    vals = Counter()
                    beta = {}
                    for t in k.box(h):
                        vals[trace_coeff(k,k.mul(t,b),M)] += 1
                        high = tuple(coef(t,i) for i in range(max(0,h-a-1),h))
                        y = trace_coeff(k,k.mul(t,J),M)
                        assert beta.setdefault(high,y)==y
                    if len(extra)<=j-a:
                        assert vals=={0:q**h}
                    else:
                        assert vals=={i:q**h//k.p for i in range(k.p)}
                    checked += 1
            # Top digits of t beyond a+1 do not enter even for h large.
            h,a = min(r,6),1
            J = k.mul(k.random(rng,a,True),monomial(r-h))
            for _ in range(25):
                t = k.random(rng,h)
                u = k.add(t,k.random(rng,h-a-1))
                assert trace_coeff(k,k.mul(t,J),M)==trace_coeff(k,k.mul(u,J),M)
            for i in range(3):
                x = k.random(rng,r)
                Y = k.add(x,k.mul(M,k.random(rng,i)))
                assert len(Y)<=r+i and k.mod(Y,M)==x
        print("COMPLETION",q,"CRT exponents 2,3,11","depths through",r,"tests",checked)


def singular_bounds(q):
    # Integer interval multiplication with a directed error at every
    # squaring. Omitted losses sum to <= 4 / ((J+1)(q-1)q^J).
    S,J = 10**52,31
    def mul(x,y):
        return (x[0]*y[0]//S,(x[1]*y[1]+S-1)//S)
    npr = {}
    ans = (S,S)
    for j in range(1,J+1):
        count,r = divmod(q**j-sum(i*v for i,v in npr.items() if j%i==0),j)
        assert not r
        npr[j] = count
        d = (q**j-1)**2
        x = (S-S//d-1,S-S//d)
        while count:
            if count&1:
                ans = mul(ans,x)
            x,count = mul(x,x),count//2
    low = Rat(ans[0],S)*(1-Rat(4,(J+1)*(q-1)*q**J))
    high = Rat(ans[1],S)
    assert 0<low<high and high-low<Rat(1,10**13)
    return low,high


def distinct(k,u):
    x = k.scale(u,k.inv[u[-1]])
    d = 1
    while 2*d<len(x):
        for f in k.monics(d):
            if not k.mod(x,f):
                assert k.irred(f)
                yield f
                while not k.mod(x,f):
                    x = k.quo(x,f)
            if 2*d>=len(x):
                break
        d += 1
    if x!=ONE:
        assert k.irred(x)
        yield x


def check_orbits():
    total = 0
    # A nonzero scalar and translation preserve the local product.
    for q,n in ((3,11),(5,8)):
        k = Field(q)
        families,counts = [],[]
        for M in [monomial(2),(0,1,1),(1 if q==3 else 2,0,1)]:
            orbit = set()
            for c,b in product(range(1,q),range(q)):
                U = (b,c)
                V = k.add(k.mul(U,U),k.add(k.scale(U,M[1]),trim([M[0]])))
                orbit.add(k.scale(V,k.inv[k.pow(c,2)]))
            families.append(orbit)
            phi = sum(k.gcd(x,M)==ONE for x in k.box(2))
            # For each slope and unit r there are phi target unit
            # residues, each giving q^(n-2) targets. Remove H=0 once.
            counts.append(q*phi*((q-1)*phi*q**(n-2)-1))
        sizes = list(map(len,families))
        assert sizes==[q,q*(q-1)//2,q*(q-1)//2]
        assert set.union(*families)==set(k.monics(2))
        total += sum(i*j for i,j in zip(sizes,counts))
        print("ORBITS",q,"quadratics",sizes,"representative legal",counts)
    assert total==3266095442
    print("ORBITS all quadratic moduli",total)


def check_witnesses():
    # Witness data only, from the small-field "census_check". All counts,
    # constants and ratios below computed from scratch.
    data = {
        3: [(9,1,2,368813,1,0,44,573739),(12,1,2,474935,1,1,145,750116),
            (10,1,2,375593,7,0,8,285949),(27,2,1,33855,4,0,0,0),
            (100,1,1,15631,1,0,0,0)],
        5: [(25,1,2,1563127,2,0,28,444627),(30,1,4,1033474,2,4,48,497165),
            (27,1,4,1167678,23,2,11,292098),(125,2,1,1250,1,0,0,0),
            (729,1,1,729,1,0,0,0)]}
    for q,rows in data.items():
        n = 11 if q==3 else 8
        k = Field(q)
        low,high = singular_bounds(q)
        cap = 10**16
        lo16 = {3:3961042816552849,5:7095443303069218}[q]
        assert lo16<=cap*low<=cap*high<=lo16+1
        print("SINGULAR",q,"times 10^16",lo16,lo16+1)
        out = []
        for code,a,lam,h,r,t,nref,ratio in rows:
            Q,H,R = (digits(z,q) for z in (code,h,r))
            lead = digits(t,q,a)
            assert coef(H,n)==k.subt[1][lam] and H
            assert k.gcd(Q,k.mul(R,k.add(k.scale(R,lam),H)))==ONE
            base = monomial(n)
            base = k.add(base,k.mul(monomial(n-a),trim(lead)))
            base = k.add(base,k.sub(R,k.mod(base,Q)))
            d = len(Q)-1+a
            count = 0
            for w in k.box(n-d):
                X = k.add(base,k.mul(w,Q))
                assert X[n-a:n]==lead and k.mod(X,Q)==R
                if k.irred(X):
                    Y = k.add(k.scale(X,lam),H)
                    count += k.irred(Y)
            assert count==nref
            mult = Rat(1)
            for t in distinct(k,H):
                N = q**(len(t)-1)
                mult *= Rat(N-1,N-2)
            V = prod(1-Rat(2-int(not k.mod(H,pi)),q**(len(pi)-1)) for pi in distinct(k,Q))
            assert V*q**(len(Q)-1)==sum(k.gcd(Q,k.mul(r,k.add(k.scale(r,lam),H)))==ONE
                                       for r in k.box(len(Q)-1))
            raw = count*n*n*V*10**6/(mult*q**(n-d))
            assert ratio<=raw/high<=raw/low<ratio+1
            out.append((count,ratio))
        print("WITNESSES",q,n,"counts and floor(1e6 R)",out)


def check_reflection():
    # A concrete arithmetic warning for the old use of (12).
    g,h,r,k0,rough,i,z = 100,20,160,0,99,100,0
    N,eta = g+h,Rat(1,10)
    tau = min(4*h,2*N-r,r-g+h+k0)
    L,B = g-h+tau-k0,2*N-tau
    s1 = L+i-1-z
    assert L==B==r and s1>2*N and i>rough and i<=B
    strong = (1-eta)*tau-i-z
    weak = strong+s1-2*N
    assert strong < -eta*rough < weak < 0
    print("REFLECT stress s'>2N",s1,"scaled exponents (12),target,(11)",weak,-eta*rough,strong)
    total = 0
    for q in (2,3,4,5,8,9):
        k = Field(q)
        Q = primes(k,2,1)[0]
        D = k.mul(T,Q)
        # Ramanujan sums, including M with repeated factors and gcd(D,X)>1.
        for X in (ONE,k.power((1,1),3),k.prod(T,T,Q,(1,1))):
            divisors = [x for d in range(len(X)) for x in k.monics(d)
                        if not k.mod(X,x) and k.gcd(x,D)==ONE]
            for r in range(1,4 if q<=4 else 3):
                actual = 0
                for M in k.monics(r):
                    if k.gcd(M,D)!=ONE:
                        continue
                    hist = Counter(trace_coeff(k,k.mul(X,w),M) for w in k.box(r)
                                   if k.gcd(w,M)==ONE)
                    assert all(hist[i]==hist[1] for i in range(1,k.p))
                    cc = sum(q**(len(u)-1)*k.mu(k.quo(M,u)) for u in divisors if not k.mod(M,u))
                    assert hist[0]-hist[1]==cc
                    actual += cc
                    total += 1
                derived = 0
                for u in divisors:
                    for j in range(r+1):
                        for h in range(r//2+1):
                            d = j+2*h
                            derived += q**max(0,r-d)*(int(len(u)-1+d==r)-int(len(u)+d==r))
                assert derived==actual
        # Reflection with an actual disjoint quadruple in the binary
        # field, and a split X in the other fields. s'>2N really occurs.
        g,h = 7,2
        A = primes(k,g,4)
        B,L = 2*(g+h)-1,g-h+1
        D = k.prod(*A)
        if q==2:
            X = Z
            for t,v in zip((T,ONE,ONE,ONE),A):
                X = k.add(X,k.mul(t,k.quo(D,v)))
            fac = list(distinct(k,X))
            x,dd = X,[1]
            for pi in fac:
                e = 0
                while not k.mod(x,pi):
                    x = k.quo(x,pi)
                    e += 1
                v = [0]*(len(dd)+e*(len(pi)-1))
                for i in range(e+1):
                    for j,z in enumerate(dd):
                        v[i*(len(pi)-1)+j] += z
                dd = v
            assert x==ONE
        else:
            X = k.prod(k.power(T,10),k.power((1,1),12))
            dd = [sum(i+j==z for i in range(11) for j in range(13)) for z in range(23)]
        assert k.gcd(X,D)==ONE and len(X)==len(dd)==B+L and dd==dd[::-1]
        def d(i):
            return dd[i] if 0<=i<len(dd) else 0
        def b(i):
            return comb(i//g+3,3) if i%g==0 else 0
        def invb(i):
            return (-1)**(i//g)*comb(4,i//g) if i%g==0 else 0
        C = [sum(Rat(b(i)*(d(j-i)-d(j-i-1)),q**i) for i in range(j+1))
             for j in range(B+L)]
        lhs = sum(C[L:B+1])
        rhs = 0
        large = 0
        for i in range(1,B+1):
            if b(i)==0:
                continue
            for ell in range(max(0,L-i),L+i):
                for z in range(ell+1):
                    a = Rat(b(i)*invb(z),q**(i+z))*C[ell-z]
                    if ell-z>2*(g+h) and a:
                        large += 1
                        assert i-z>1
                    rhs += a
        assert lhs==rhs
        # The range of s' is the issue, even if its coefficient vanishes.
        assert L+2*g-1>2*(g+h) and large>0
        print("REFLECT",q,"actual disjoint" if q==2 else "split X",
              "degrees",len(D)-1,len(X)-1,"nonzero s'>2N terms",large)
    print("RAMANUJAN direct unit sums",total)


def random_prime(k,rng,d):
    while True:
        f = k.random(rng,d,True)
        if k.irred(f):
            return f


def check_rows():
    rng = Random(34083)
    for q in (2,3,4,5,7,8,9,25,27):
        k = Field(q)
        p = k.p
        v = 7
        Q = k.mul(T,T)
        classes = {}
        while True:
            t = random_prime(k,rng,v)
            key = (t[v-1],k.mod(t,Q))
            if key in classes and classes[key]!=t:
                E1,E2 = classes[key],t
                break
            classes[key] = t
        J1,J2 = random_prime(k,rng,v+2),random_prime(k,rng,v+1)
        B = k.mul(E2,J1)
        J = k.mul(J1,J2)
        a,f = 1,2
        n = ((v+len(J)-1+f+a+3+p-1)//p)*p
        m = n-v-len(J)+1
        # Exercise prescribed top data and a repeated class simultaneously.
        good = 0
        for lam in sorted({1,q-1}):
            H = k.add(monomial(n,k.subt[1][lam]),k.power((0,1,1),p))
            assert H and not k.der(H) and not k.mod(H,Q)
            if k.gcd(k.mul(E1,B),k.mul(Q,H))!=ONE or k.gcd(H,J)!=ONE:
                continue
            eqs = [(k.mul(k.minus(H),k.invmod(k.scale(e,lam),j)),j)
                   for e,j in [(E1,J1),(E2,J2)]]+[(ONE,Q)]
            c,M = crt(k,eqs)
            U = k.add(monomial(n-v),monomial(n-v-1,q-1))
            A = k.add(U,k.sub(c,k.mod(U,M)))
            assert len(A)==n-v+1 and M==k.mul(J,Q)
            z = k.mod(k.prod(H,k.sub(E1,E2),k.invmod(k.mul(E1,J2),B)),B)
            assert k.gcd(B,z)==ONE
            x0 = k.mul(E1,A)
            for _ in range(10):
                t = k.random(rng,m-f-a)
                At = k.add(A,k.mul(M,t))
                X1,X2 = k.mul(E1,At),k.mul(E2,At)
                C1 = k.quo(k.add(k.scale(X1,lam),H),J1)
                C2 = k.quo(k.add(k.scale(X2,lam),H),J2)
                assert C1[-1]==C2[-1]==1 and len(C2)==len(B)+m
                assert k.mod(X1,Q)==k.mod(X2,Q)==k.mod(x0,Q)
                assert X1[n-a:]==X2[n-a:]==x0[n-a:]
                assert k.mod(C2,B)==z and k.gcd(k.prod(C1,C2),Q)==ONE
                good += 1
        assert good==10*(1+(q>2))
        for H in (0,1):
            if q==2 and H:
                assert not any(x and k.a[x][H] for x in range(q))
                continue
            U = Rat(q-1,q)
            V = Rat(q-1-H,q)
            assert sum(bool(x and y and k.subt[k.m[x][y]][H])
                       for x,y in product(range(q),repeat=2))==q*q*U*V
            for e1,e2 in product(range(1,q),repeat=2):
                survived = Rat(sum(bool(x and k.a[k.m[e1][x]][H]
                                            and k.a[k.m[e2][x]][H])
                                   for x in range(q)),q)
                assert survived<=V*V/U*(1+(e1==e2)*Rat(20,q))
                if not H:
                    assert survived==V*V/U
        print("ROWS",q,"two-copy top and T^2 tests",good,"H'=0 and Q|H, local counts exact")


def check_bundle():
    from pathlib import Path
    import re
    from hashlib import sha256
    def read(name):
        if 'BUNDLE_TEXT' in globals():
            return BUNDLE_TEXT[name]
        base = Path(__file__).resolve().parent.parent
        mapping = {
            'paper/main.tex': base / 'paper/allq-prescribed/main.tex',
            'MANUSCRIPT.md': base / 'paper/allq-prescribed/MANUSCRIPT.md',
            'recount_p3.log': base / 'scripts/allq_prescribed_recount.log',
        }
        return mapping.get(name, base / name).read_text(encoding='utf8')
    source = read('paper/main.tex')
    overview = read('MANUSCRIPT.md')
    for name,body in [('paper/main.tex',source),('MANUSCRIPT.md',overview)]:
        forbidden = r'/(?:Volumes|Users|home|root|tmp)/|\b\d+\.\d+\.\d+\b|\$|\?\?|\\boxed|\.md\]\(\.\./'
        assert not re.search(forbidden,body,re.I),name
        assert '0.397333503283433615' in body and '12,586,387,194' in body
        assert all(ref in body for ref in ('2612.03481v2','2612.02006v1','2612.01695v1'))
        print('TEXT',name,'privacy clean, sha256',sha256(body.encode()).hexdigest())
    assert len(re.findall(r'\\paragraph\{[a-z]+[A-Z]\w*\.\}',source.split('Eight finite targets for Lean 4}')[-1]))==8
    assert source.count(r'\author{OurGoldbachProofs}')==source.count(r'\author{')==1
    assert re.search(r'\\end\{abstract\}\s*\\tableofcontents',source)
    assert all(s in source for s in ('(E8)',r'\kappa^{10000}',r'\pi^2',r"s'>2N",'least nonzero','constant unit',r'\lceil dn\rceil-1'))
    assert not re.search(r'\\begin\{(?:theorem|definition)\}\[',source)
    assert set(re.findall(r'\\ref\{([^}]+)\}',source))<=set(re.findall(r'\\label\{([^}]+)\}',source))
    rows = read('recount_p3.log').splitlines()
    legal = [int(m[1]) for line in rows if (m:=re.search(r' legal=(\d+)',line))]
    assert rows[-1]=='PASS' and len(legal)==28 and sum(legal)==12586387194
    print('RECORDED C++ rows',len(legal),'legal',sum(legal),'separate enumeration')
    upper = Rat(397333503283433615,10**18)
    assert upper < Rat(2,5) and Rat(2,5)-upper==Rat(2666496716566385,10**18)
    print('MARGIN 0.397333503283433615 < 2/5, gap',Rat(2,5)-upper)


SUITES = (check_bundle,check_fields,check_census,check_orbits,check_witnesses,check_empty,check_deep,check_binary,
          check_rows,check_constant,check_squares,check_projection,check_collision,check_chen,
          check_as,check_lattice,check_hankel,check_odd_shift,check_cubic,check_syzygy,
          check_completion,check_reflection,check_regions,check_length,
          check_labels,check_recurrence,check_price)


def main():
    tests = {f.__name__.removeprefix("check_"):f for f in SUITES}
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry",action="store_true")
    mode.add_argument("--only",choices=tests)
    opts = ap.parse_args()
    if version_info<(3,10) or flags.optimize:
        raise RuntimeError("Use ordinary Python 3.10+ with assertions enabled")
    assert len(tests)==len(SUITES)
    if opts.dry:
        print("Dry check only.",len(tests),"suites registered. No arithmetic run.")
        return
    if opts.only:
        tests[opts.only]()
        return
    print("Prescribed affine pairs | independent finite checks | exact rational rounding")
    for name,f in tests.items():
        print("==",name,"==",flush=True)
        f()
    print("PASS")


if __name__=="__main__":
    main()
