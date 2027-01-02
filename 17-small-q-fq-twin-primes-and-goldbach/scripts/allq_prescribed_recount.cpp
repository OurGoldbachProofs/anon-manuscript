// Independent single-thread direct counts for the prescribed classes and deep q=4.
// No Walsh or modular transform. Each element of each oriented prime
// pair is used explicitly. Compile with g++ -O3 -std=c++17.
#include <algorithm>
#include <cassert>
#if defined(NDEBUG)
#error Assertions are required for this verifier
#endif
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using i64 = int64_t;
using i128 = __int128_t;
using u16 = uint16_t;
static constexpr i64 scale = 10000000000000000LL;
struct Field {
    int q, n, a[10][10]{}, m[10][10]{}, neg[10]{}, pw[25]{};
    bool even;
    vector<vector<int>> primes;
    Field(int q_,int n_):q(q_),n(n_),even(q%2==0),primes(n+1) {
        assert(q==2 || q==3 || q==4 || q==5 || q==7 || q==8 || q==9);
        pw[0]=1;
        for(int j=1;j<=n+1;j++) pw[j]=pw[j-1]*q;
        for(int i=0;i<q;i++) for(int j=0;j<q;j++) {
            if(even) {
                a[i][j]=i^j;
                int t=0, x=i, y=j, mod=(q==2?3:q==4?7:11);
                while(y) {
                    if(y&1) t^=x;
                    x<<=1;
                    if(x>=q) x^=mod;
                    y>>=1;
                }
                m[i][j]=t;
            } else if(q==9) {
                int r=i%3,s=i/3,t=j%3,u=j/3;
                a[i][j]=(r+t)%3+3*((s+u)%3);
                m[i][j]=(r*t+6-s*u)%3+3*((r*u+s*t)%3);
            } else {
                a[i][j]=(i+j)%q;
                m[i][j]=(i*j)%q;
            }
            if(a[i][j]==0) neg[i]=j;
        }
        for(int i=1;i<q;i++) for(int j=1;j<q;j++) assert(m[i][j]);
        for(int d=1;d<=n;d++) {
            vector<uint8_t> bad(pw[d]);
            for(int j=1;2*j<=d;j++) for(int f:primes[j]) {
                int base=(f-pw[j])*pw[d-j];
                auto mark=[&](int index){bad[index]=1;};
                enumerate(f,d-j,base,mark);
            }
            for(int u=0;u<pw[d];u++) if(!bad[u]) primes[d].push_back(pw[d]+u);
            int tot=0;
            for(int j=1;j<=d;j++) if(d%j==0) tot+=j*primes[j].size();
            assert(tot==pw[d]);
        }
        cout<<"FIELD "<<q<<" n="<<n<<" irreducibles="<<primes[n].size()<<endl;
    }
    int deg(int f) const {
        int d=-1;
        while(f) {f/=q; d++;}
        return d;
    }
    int add(int x,int y) const {
        if(even) return x^y;
        int u=0,b=1;
        while(x && y) {
            u+=a[x%q][y%q]*b;
            x/=q; y/=q;
            if(x || y) b*=q;
        }
        return u+b*(x+y);
    }
    int times(int s,int x) const {
        if(s==1 || !x) return x;
        if(!s) return 0;
        int u=0,b=1;
        while(x) {
            u+=m[s][x%q]*b;
            x/=q;
            if(x) b*=q;
        }
        return u;
    }
    int product(int f,int g) const {
        int z=0,b=1;
        while(f) {
            z=add(z,b*times(f%q,g));
            f/=q;
            if(f) b*=q;
        }
        return z;
    }
    pair<int,int> divmod(int x,int monic) const {
        int f=deg(monic),u=0;
        for(int d=deg(x);d>=f;d--) {
            int t=x/pw[d];
            u+=t*pw[d-f];
            x=add(x,times(neg[t],monic)*pw[d-f]);
        }
        return {u,x};
    }
    // Generate X+f*V_l once by independent translates in each coordinate.
    template<class Func> void enumerate(int f,int l,int X,Func &act) const {
        if(l==0) {act(X); return;}
        enumerate(f,l-1,X,act);
        for(int i=1;i<q;i++)
            enumerate(f,l-1,add(X,times(i,f)*pw[l-1]),act);
    }
};

struct Count {
    i64 trials=0,empty=0,sum=0,below=0;
    int minv=1<<28,maxv=-1;
    i64 bestnum=1, bestden=0;
    void add(int c) {
        trials++;
        empty+=(c==0); sum+=c;
        minv=min(minv,c); maxv=max(maxv,c);
    }
    void ratio(int c,int u,int v,int test) {
        below+=(c<test);
        if(i64(c)*v*bestden<bestnum*u) {
            bestnum=i64(c)*v;
            bestden=u;
        }
    }
};

struct Predictions {
    const Field& K;
    int Q,f,k,q,n,W, vn=1,vd=1;
    i64 lower;
    vector<int> num,den,threshold;
    Predictions(const Field& field,int mod,int a):K(field),Q(mod),f(K.deg(Q)),
         k(K.n-f-a),q(K.q),n(K.n),W(K.pw[k]) {
        assert(q==3 || q==5);
        // Enclosures verified from degree 31 by check_witnesses.
        lower=q==3?3961042816552849LL:7095443303069218LL;
        int size=K.pw[n+1];
        num.assign(size,1);
        den.assign(size,1);
        threshold.assign(size,0);
        for(int j=1;j<=n;j++) for(int g:K.primes[j]) {
            int r=K.pw[j];
            if(j<=f && K.divmod(Q,g).second==0) {vn*=r-2; vd*=r; continue;}
            auto mark=[&](int h) {
                if(!h) return;
                num[h]*=r-1; den[h]*=r-2;
                assert(num[h]<=K.pw[n]);
            };
            K.enumerate(g,n+1-j,0,mark);
        }
        for(int h=1;h<size;h++) {
            int u=num[h],v=den[h];
            i128 x=i128(W)*vd*u, y=i128(8)*n*n*vn*v*scale;
            threshold[h]=int((x*lower+y-1)/y);
            assert(threshold[h]==(x*(lower+1)+y-1)/y);
        }
        // Replace the target by its radix of remainder followed by quotient.
        vector<int> U(size),V(size),T(size);
        for(int id=0;id<size;id++) {
            int h=K.add(K.product(Q,id%K.pw[n+1-f]),id/K.pw[n+1-f]);
            U[id]=num[h]; V[id]=den[h]; T[id]=threshold[h];
        }
        num.swap(U); den.swap(V); threshold.swap(T);
    }
    int floor_min(const Count& c) const {
        i128 z=i128(c.bestnum)*n*n*vn*1000000*scale;
        i128 d=i128(c.bestden)*W*vd;
        int x=int(z/(d*lower));
        assert(x==z/(d*(lower+1)));
        return x;
    }
};


Count recount(const Field& K,int Q,int a,int only,i64 trials,i64 empty,
             int lo,int hi=-1,i64 below=-1,int scaled=-1) {
    const int q=K.q,n=K.n,f=K.deg(Q),k=n-f-a,W=K.pw[k];
    assert(k>=1 && W<=65535);
    const bool normalized=scaled>=0;
    vector<Predictions> model;
    if(normalized) model.emplace_back(K,Q,a);
    vector<int> groups;
    vector<vector<int>> xs(K.pw[f+a]);
    for(int r=0;r<K.pw[f];r++) {
        bool unit=true;
        for(int j=1;j<=f;j++) for(int g:K.primes[j])
            if(!K.divmod(Q,g).second && !K.divmod(r,g).second) unit=false;
        if(unit) for(int h=0;h<K.pw[a];h++) groups.push_back(r*K.pw[a]+h);
    }
    for(int x:K.primes[n]) {
        auto [z,r]=K.divmod(x,Q);
        int id=r*K.pw[a]+(z/W-K.pw[a]);
        assert(id>=0 && id<int(xs.size()));
        xs[id].push_back(z%W);
    }
    // For odd q build translations indexed by a single low coordinate.
    // All char-2 difference tables reduce to the bitwise XOR operation.
    vector<u16> tr;
    if(!K.even) {
        tr.resize(size_t(W)*W);
        for(int x=0;x<W;x++) for(int y=0;y<W;y++) tr[size_t(x)*W+y]=K.add(x,y);
    }
    vector<u16> counts(W);
    const bool check_one=q==2 && K.divmod(Q,3).second;
    if(check_one) assert(Q==4 && a==1);
    const bool deep=q==4 && n==10 && Q==275 && a==1;
    vector<pair<int,Count>> target;
    if(deep && only==1) for(int H:{1,2,4,20,K.pw[9],288397,K.pw[10]-1}) {
        auto [z,r]=K.divmod(H,Q);
        target.push_back({r*q*W+z,Count()});
    }
    Count output;
    for(int lam=1;lam<q;lam++) {
        if(only && lam!=only) continue;
        const int t=K.neg[lam];
        Count c;
        // Reconstruct every unrestricted shift by marginalization.
        const bool marginal=(q==2 && n==20) || (q==4 && n==10) ||
            (q==7 && n==7) || (q==8 && n==6) || (q==9 && n==6);
        vector<int> hist(marginal ? K.pw[n] : 0);
        for(int u:groups) {
            vector<int> ta;
            for(int x:xs[u]) ta.push_back(K.times(t,x));
            for(int v:groups) {
                fill(counts.begin(),counts.end(),0);
                if(K.even) {
                    for(int x:ta) for(int y:xs[v]) counts[x^y]++;
                } else {
                    for(int x:ta) {
                        auto row=&tr[size_t(x)*W];
                        for(int y:xs[v]) counts[row[y]]++;
                    }
                }
                int start=(u==v && lam==1);
                if(start) assert(counts[0]==xs[u].size());
                if(normalized) {
                    // H=Q[(1-lambda)T^(n-f)+delta_top*T^k+offset]+delta_r.
                    const int r=K.add(v/K.pw[a],K.times(t,u/K.pw[a]));
                    const int h=K.add(v%K.pw[a],K.times(t,u%K.pw[a]));
                    int id=r*K.pw[n+1-f]+K.a[1][t]*K.pw[n-f]+h*W;
                    const auto &p=model[0];
                    for(int i=start;i<W;i++) {
                        int z=counts[i];
                        c.add(z);
                        output.ratio(z,p.num[id+i],p.den[id+i],p.threshold[id+i]);
                    }
                } else if (check_one) {
                    // Q=T^2 in the small binary table. H(0)=0 already
                    // follows from unit residues. At 1 use the parity of H.
                    int a1=(u/K.pw[a])^(v/K.pw[a])^(u%K.pw[a])^(v%K.pw[a]);
                    for(int i=start;i<W;i++) {
                        if(!__builtin_parity(unsigned(i^a1))) c.add(counts[i]);
                        else assert(!counts[i]);
                    }
                } else {
                    for(int i=start;i<W;i++) c.add(counts[i]);
                    if(marginal) {
                        int r=K.add(v/K.pw[a],K.times(t,u/K.pw[a]));
                        int h=K.add(v%K.pw[a],K.times(t,u%K.pw[a]));
                        int base=(r*K.pw[a]+h)*W;
                        for(int i=start;i<W;i++) hist[base+i]+=counts[i];
                    }
                    if(deep && lam==1) {
                        int r=((u/q)^(v/q))*q+((u%q)^(v%q));
                        for(auto& row:target) if(r==row.first/W)
                            row.second.add(counts[row.first%W]);
                    }
                }
            }
        }
        i64 P=K.primes[n].size(),C=groups.size();
        assert(c.trials==C*C*(check_one?W/2:W)-(lam==1)*C && c.sum==P*P-(lam==1)*P);
        if(marginal) {
            int targets=0,smallest=K.pw[n];
            i64 num=0;
            for(int count:hist) if(count) {
                targets++;
                smallest=min(smallest,count);
                num+=count;
            }
            assert(targets==K.pw[n]/(q==2?4:1)-(lam==1));
            assert(num==c.sum);
            int expect=q==2?8446:q==4?(lam==1?6066:6178):q==7?
                (lam==1?13426:13355):q==8?(lam==1?5820:5984):(lam==1?12518:12465);
            assert(smallest==expect);
            cout<<"MARGINAL q="<<q<<" n="<<n<<" slope="<<lam<<" Qcode="<<Q
                <<" targets="<<targets<<" min="<<smallest<<endl;
        }
        output.trials+=c.trials;
        output.empty+=c.empty;
        output.sum+=c.sum;
        output.minv=min(output.minv,c.minv);
        output.maxv=max(output.maxv,c.maxv);
    }
    cout<<"q="<<q<<" n="<<n<<" Qcode="<<Q<<" a="<<a<<" slope=";
    if(only) cout<<only; else cout<<"all";
    cout<<" legal="<<output.trials<<" empty="<<output.empty<<" counts=["<<output.minv
        <<","<<output.maxv<<"] sum="<<output.sum;
    if(normalized) cout<<" below1/8="<<output.below<<" floor="<<model[0].floor_min(output);
    cout<<endl;
    assert(trials==output.trials && empty==output.empty && lo==output.minv);
    if(hi!=-1) assert(hi==output.maxv);
    if(normalized) assert(output.below==below && model[0].floor_min(output)==scaled);
    if(deep && only==1) {
        i64 empties=0, trials=0;
        for(auto &[id,data]:target) {
            int H=K.add(id/(q*W),K.product(Q,id%(q*W)));
            cout<<"DEEP H="<<H<<" cells="<<data.trials<<" empty="<<data.empty
                <<" min="<<data.minv<<" max="<<data.maxv<<" total="<<data.sum<<endl;
            if(H==1) assert(data.trials==896 && data.empty==6 && data.sum==6772);
            if(H==2) assert(data.trials==896 && data.empty==2 && data.sum==6772);
            empties+=data.empty;
            trials+=data.trials;
        }
        assert(trials==6272 && empties==8);
    }
    return output;
}

int main() {
    // The first 25 rows check the entries of the source tables.
    {
        Field k(3,11);
        recount(k,9,1,0,4251510,0,39,-1,0,573739);
        recount(k,12,1,0,1889556,0,145,-1,0,750116);
        recount(k,10,1,0,7558248,0,8,-1,0,285949);
        recount(k,27,2,0,38263590,1392,0,-1,2732,0);
        recount(k,100,1,0,68024232,458264,0,-1,458508,0);
    }
    {
        Field k(5,8);
        recount(k,25,1,0,124999900,0,26,-1,0,444627);
        recount(k,30,1,0,79999920,0,48,-1,0,497165);
        recount(k,27,1,0,179999880,0,11,-1,0,292098);
        recount(k,125,2,0,3124997500LL,133646301,0,-1,133646301,0);
        recount(k,729,1,0,4499997000LL,512030955,0,-1,512030955,0);
    }
    {
        Field k(2,20);
        recount(k,20,2,1,4194288,0,448,1336);
    }
    {
        Field k(4,10);
        recount(k,19,1,1,37748688,0,144,867);
        recount(k,19,1,2,37748736,0,149,884);
    }
    {
        Field k(7,7);
        recount(k,49,1,1,207532542,0,28,188);
        recount(k,49,1,6,207532836,0,22,190);
    }
    {
        Field k(8,6);
        recount(k,68,1,1,102760000,42,0,50);
        recount(k,68,1,2,102760448,0,1,54);
    }
    {
        Field k(9,6);
        recount(k,81,1,1,306109368,0,4,71);
        recount(k,81,1,3,306110016,0,3,80);
        recount(k,81,1,8,306110016,0,1,74);
    }
    // The five smaller repeated-modulus rows.
    {
        Field k(2,16);
        recount(k,4,1,1,65532,0,172);
    }
    {
        Field k(4,7);
        recount(k,16,1,1,589776,72,0);
    }
    {
        Field k(7,4);
        recount(k,49,1,6,605052,315021,0);
    }
    {
        Field k(8,4);
        recount(k,64,1,1,1605184,776146,0);
    }
    {
        Field k(9,4);
        recount(k,81,1,3,3779136,1752656,0);
    }
    // Extend the q=4 negative control to the entire deep modulus.
    // Exchanging the roles of X and Y inverts the slope.
    {
        Field k(4,10);
        recount(k,275,1,1,943717440,85605,0,68);
        auto b=recount(k,275,1,2,943718400,79656,0,72);
        auto c=recount(k,275,1,3,943718400,79656,0,72);
        assert(b.sum==c.sum && b.empty==c.empty && b.maxv==c.maxv);
    }
    cout<<"PASS"<<endl;
}

