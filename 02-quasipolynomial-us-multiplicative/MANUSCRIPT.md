# 任意一有界乘性函数的高阶一致性与减模

**独立纸笔推理手稿 · OurGoldbachProofs · 2026 年 12 月**

这份笔记从一个可以手算的矛盾出发。假设一个乘性函数减去模型后，在每条等差数列上都几乎相消，却仍能跟某条多项式幂零轨道同步。挑出一个乘性分量，拆出素因子，用四角平均迫使**轨道本身**降阶。轨道变简单，原来的差就可以继续跟这条轨道比较。最后轨道变成常数，矛盾恰好落在原来的差上。

这是依赖文末所列公开定理的无条件纸面推导。所有阶数固定，输入中的有效幂次保留为参数。有限算例只核对恒等式与预算。未进行 Lean 4 核验。

## 一、先定量词，再算损失

取整数 $X\ge16$，$[X]=\{1,\ldots,X\}$，$L=\log\log X$，$e(t)=\exp(2\pi it)$。除 $\log_2$ 外均为自然对数。函数可随 $X$ 改变，$f(1)=1$，$|f|\le1$，只在 $(a,b)=1$ 时要求 $f(ab)=f(a)f(b)$。记

$$
Q_X=(\log(2X^2))^{1/125},\qquad
m_T=\min_{\substack{q\le Q_X,\ \chi\bmod q\\|t|\le T}}
\sum_{p\le X/2}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p}.
$$

$p$ 总表示素数，含模一角色和诱导角色。写 $m=m_{X^2}$，另约定 $m_0=m_{\log X}$。两者都是距离的**平方**，$0\le m\le m_0\le2L+O(1)$。若 $S$ 是素数集，$\mathbb D_S(v,w)^2$ 表示相同的和，分子换成 $1-\Re(v(p)\overline{w(p)})$。平方根满足三角不等式。每个素数处把三个复数分别补成单位向量，各自的补长放在不同正交坐标上。两向量的平方距离就是相应分子的两倍，再对素数作权 $1/(2p)$ 的直和即可。

对有限正公差等差数列 $P\subset[X]$，包括单点，定义

$$
\Delta_X(a)=\max_P X^{-1}\left|\sum_P a\right|,\quad
\mathcal C_X(a)=\sup_{P,F,g}X^{-1}\left|\sum_P a(n)F(g(n)\Gamma)\right|.
$$

两个分母始终是 $X$。固定 $s\ge2$ 后，下文的 $c_s,C_s$ 可逐行改变，只依赖 $s$。测试的度数上限 $s-1$，维数上限 $D\ge2$，复杂度和 Lipschitz 范数上限 $M\ge2$，$|F|\le1$。

- **A** 对任意上述函数，$\|f\|_{U^s[X]}\ll_s\exp(-c_s m_0^{1/E_s})$，$\mathcal C_X(f)\ll_s\min(1,M\exp(-c_sm_0/D^{b_s}))$。可换成 $m$。$E_2=1$。
- **B** 对任意有限组合 $a=\sum_i c_i f_i$，$\sum_i|c_i|\le1$，若一次测试至少给出 $\rho X$，则
  $$
  \min(L,\log(1/\Delta_X(a)))\le C_s D^{b_s}\log(2M/\rho).
  $$
  若 $\Delta_X=0$ 则第二项读作无穷。
- **C** 设 $Y=(\log X)^{10^{-6}}$。下文构造同一个 $f_{\rm pret}$ 供所有阶数使用。$\Delta_X(f-f_{\rm pret})\ll Y^{-1}$，余项满足 A 的两式，把 $m_0$ 换为 $L$。
- **D** 一阶几乎处处用短区间均值定理。高阶近全长窗有逐窗定量结论。固定时间截断 $X^2$ 时，$s\ge3$、$H\le C X^{1-2/s}$ 已有同一个函数在每一窗上反驳衰减。各自的量词与误差见第七节。

### 立方体与轨道

长 $H$ 的整数区间 $I$ 上，列出所有 $(n,h_1,\ldots,h_s)\in\mathbb Z^{s+1}$ 使 $n+\epsilon\cdot h\in I$ 对每个 $\epsilon\in\{0,1\}^s$ 成立。正负步、零步都算。对每组取

$$
\prod_\epsilon \mathfrak C^{|\epsilon|}v(n+\epsilon\cdot h),
\qquad \mathfrak C z=\bar z.
$$

这些数的平均是 $\|v\|_{U^s(I)}^{2^s}$。一阶等于均值模的平方。平移到 $[H]$ 并在模 $R>4H$ 的循环群零延拓，每条边有唯一落在 $[-H+1,H-1]$ 的提升，平行边相同。因此区间范数等于群范数除以区间指标的群范数。基点取前半段，步长取 $0$ 到 $H/(2s)$，得立方体总数 $\asymp_s H^{s+1}$。若 $R\asymp_s H$，归一化代价有界。群上反复 Cauchy–Schwarz 控制均值，且次数小于 $s$ 的相位在每个立方体上抵消，故

$$
|\mathbb E_I v(n)e(P(n))|\ll_s\|v\|_{U^s(I)}\quad(\deg P<s).
$$

幂零流形写成 $G/\Gamma$。$G$ 连通单连通，滤过 $G=G_0=G_1\supseteq\cdots\supseteq G_s=\{1\}$ 为闭连通子群，$[G_i,G_j]\subseteq G_{i+j}$，各层与格的交余紧。适配的 Mal'cev 基有至多 $D$ 个向量，末段张成各层，第二类有序指数坐标把格写成整数点。$[X_i,X_j]$ 只含下标大于 $\max(i,j)$ 的向量，系数既约分子分母绝对值至多 $M$。右不变链度量每段取 $xy^{-1},yx^{-1}$ 坐标最大范数的较小者，再取商度量。Lipschitz 范数为上确界加斜率上界。轨道的任意 $j$ 次迭代差分落在 $G_j$，差分为 $g(n+h)g(n)^{-1}$，轨道系数不限。

下中心列 $G^{(1)}=G$，$G^{(j+1)}=[G,G^{(j)}]$。最后非平凡项的下标叫步数 $\ell$，点为零步。它可以小于滤过次数。垂直特征满足 $F(zx)=e(\xi(z))F(x)$，$\xi$ 是末级中心群上对格取整数的实同态，频率大小用 $e(\xi)$ 在中心环面上的 Lipschitz 半范数。

## 二、从任意相关到素数卷积

### 1. 最先要避开的错误

若一开始便从 $f-Bu$ 中抽出 $f$ 或 $u$，最后只得到某一项在 AP 上有大和。两项完全可能恰好相消。正确做法先对 $a1_P$ 垂直分解，保留一张写着原组合相关的纸。另取一张纸做素数拆分。后者只要能给出轨道分解，就回到第一张纸上继续。这样不必为一般乘性函数制造 Vaughan 恒等式，也无需定性紧致性传递。后续有效性还依赖小模数的选择，第八节单独处理可能的实零。

### 2. 二分与垂直分解

设 $L>K_sD^{b_s}\log(2M/\rho)$，否则 B 已成立。先把 $X$ 替换为 $\lfloor X/2\rfloor$，拿出 $(\lfloor X/2\rfloor,2\lfloor X/2\rfloor]$，奇数时损失一个端点。重复至剩余长度 $\le\rho X/4$。单点共 $O(\log(2/\rho))\le\rho X/4$。各块总长至多 $X$，故有一块 $I=(Z,2Z]$，$Z\ge\rho X/16$，相关至少 $\rho Z/2$。以后固定这块。

初值 $h_0=\lceil\log_2(4M/\rho)\rceil$。高度 $h$ 表示有 $P\subset I$，相关 $\ge2^{-h}Z$，复杂度与 Lipschitz 范数 $\le2^h$。零步时 $F$ 恒定。正步时用 Teräväinen v2 引理 3.10，区间取整个 $I$，输入 $a1_P$，阶数参数取 $s$，步数参数取 $\ell$。损失至多 $U=(2^{2h})^{D^{C_s'}}$。零频是沿末级中心环面平均，商掉该群，步数至少降一。非零频商去实同态 $\xi$ 的连通核，末级下中心群变为一维。两支维数都不增，新相关至少 $2^{-h}Z/U$。

取整数 $v\ge\max(1,C_s')$，$r=CD^v h\ge h+\log_2U$。非零支保留

$$
\left|\sum_{n\in P} a(n)F(g(n)\Gamma)\right|\ge2^{-r}Z,\quad
|\xi|,\ \|F\|_{\rm Lip},\ \text{复杂度}\le2^r. \tag{原和}
$$

由系数绝对值和 $\le1$，存在 $u=f_i$ 满足同一下界。这时才开始第二张纸。

### 3. 自适应素数带

定 $P_0=2^{2^{8r}}$，$P_2=2^{2^{16r}}$，$\mathcal P=\{p:P_0<p\le P_2\}$，$k(n)=\sum_{p\in\mathcal P}1_{p\mid n}$。记 $\lambda=21rD^c$。暂用 $\log_2\log_2 Z\ge64\lambda$，下一节在选带之前一次验证。于是 $\log_2 P_2\le\sqrt{\log_2 Z}$，$P_2\le Z^{1/10}$。

Mertens 给 $S=\sum_{\mathcal P}p^{-1}=8r\log2+O(1)\le7r$，$\prod_{\mathcal P}(1-1/p)\ll2^{-8r}$。取偶数 $J=200r$。若 $k>0$，则 $\sum_{j=0}^J(-1)^j\binom kj=\binom{k-1}J\ge0$，若 $k=0$ 则为一。把每个平方自由乘积 $d$ 在 $I$ 的倍数数目写成 $Z/d+O(1)$。舍入总误差和主项尾部分别满足

$$
(2P_2)^J\le Z^{1/4},\qquad
\sum_{j>J}\frac{S^j}{j!}\le2\left(\frac{7er}{J+1}\right)^{J+1}\le2^{-10r}.
$$

第一式取二进制对数后只需 $200r(1+2^{16r})\le2^{64\lambda}/4$。故避带点数 $\ll Z2^{-8r}$。

若命中且无带内平方，则每个命中素数 $p$ 都满足 $(p,n/p)=1$，$1+k(n/p)=k(n)$。数一遍恰有 $k(n)$ 份，故

$$
u(n)=\sum_{\substack{p\in\mathcal P\\pb=n}}u(p)\frac{u(b)}{1+k(b)}.
$$

有平方时分母仍 $\ge k(n)$，右侧模至多一。平方例外数 $\le2Z\sum_{p>P_0}p^{-2}\ll Z/P_0$。总相关损失 $\ll Z2^{-8r}$。绝不能除以 $u(p)$。

二进制块恰有 $2^{16r}-2^{8r}$ 个，故一块 $(A,2A]$ 贡献至少 $2^{-17r-1}Z\ge\delta Z$，$\delta=2^{-20r}$。令 $\alpha(a)=1_{a\in\mathcal P\cap(A,2A]}u(a)$，$\beta(b)=u(b)/(1+k(b))$。分母仍数整条带。任意 $V\ge1$ 有

$$
\sum_{a\le V}|\alpha(a)|^2\le V\le\delta^{-1}V,\qquad
\sum_{b\le V}|\beta(b)|^4\le V\le\delta^{-2}V.
$$

这就是定义 4.1(ii) 需要的两个矩，卷积相关在 $P$ 上达到门槛。

## 三、怎样回到原和

### 1. 非交换情形

$\ell\ge2$ 时对命题 5.2 逐项代入。$d=s-1$，实际步数 $\ell\in[2,d]$，局部 $X=H=Z$，$M_{\rm loc}=2^r$，$\delta\le1/10$，$0<|\xi|\le2^r/\delta$。末级一维，$\alpha$ 支撑在 $(A,2A]$，最大 AP 和包含上一步的 $P$。取整数 $c$ 支配所有这些步数的维数指数，统一放大到

$$
Q=(2^r/\delta)^{D^c}=2^{21rD^c}=2^\lambda .
$$

因 $r\ge CD$，$\log_2(21rD^c)\le\log_2 21+(c+1)\log_2r<8r$，故 $Q<P_0\le A$。又 $Q,A\le Z^{1/10}$，故 $QA<Z$ 且 $QZ/A<Z$。排除短边支，得到 $g=\epsilon g_*\gamma$。$G_*$ 是步数至多 $\ell-1$ 的有理子群，$g_*$ 在其中取值。$\gamma$ 每个值有不超过 $Q$ 的正整数幂入格，模格周期 $\le Q$。$\epsilon$ 到单位元距离 $\le Q$，相邻距离 $\le Q/Z$。

回到原和。按周期分班，再按长度 $\lfloor Z/(100Q^4)\rfloor$ 的整数段切，共 $O(Q^5)$ 条 AP。每段选 $n_0$ 冻结 $\epsilon$，由右不变性每项误差 $\le2^r Q/(100Q^4)\le1/(100Q^2)$。原和至少 $Z/Q$，所以一段留下 $\gg Z/Q^6$。该段上 $\gamma(n)\Gamma=\gamma_0\Gamma$。必须改格为

$$
\Gamma'=G_*\cap\gamma_0\Gamma\gamma_0^{-1},\qquad
F'(h\Gamma')=F(\epsilon(n_0)h\gamma_0\Gamma).
$$

代入 $h\gamma'$ 可直接查良定义。Leng 附录 B.6、B.13(iii) 给坐标绝对值 $\le1$、有理性至多 $Q^{(D+2)^{O_s(1)}}$ 的代表。B.15、B.12 给 $\gamma_0^{-1}G_*\gamma_0$ 相对原格的适配基，共轭回去就是 $\Gamma'$ 的基，滤过各层正规。写 $z=\gamma_0^{-1}h\gamma_0$，先用 B.3 控制 $\epsilon(n_0)\gamma_0$ 坐标，再用 B.4 控制左移，用 B.9 比较子流形度量。复杂度与 Lipschitz 范数同为 $Q^{D^{O_s(1)}}$。这一段对应 Teräväinen 的 (7.12)–(7.13) 及紧随其后的估计。

### 2. 交换情形

$\ell=1$ 时整个群一维，垂直特征是常数乘 $e(R(n))$，$\deg R\le s-1$。原和保证 $|P|\ge2^{-r}Z$，公差 $q\le2^{r+1}$。把 $P$ 写成区间 $J$ 与模 $q$ 条件的交。对第二张纸上的卷积相关展开剩余类指标，$q$ 个系数的模都是 $1/q$。某个 $R_1(n)=R(n)+jn/q$ 满足

$$
\left|\sum_{A<a\le2A,\ ab\in J}\alpha(a)\beta(b)e(R_1(ab))\right|\ge\delta Z.
$$

此处 $a$ 是坐标，原组合写成 $a(n)$。令 $B_1=Z/A$，外矩形 $(A,2A]\times[B_1/2,2B_1]$ 的两轴各均分 $m_1=\lceil1000/\delta\rceil$ 份。两条边界 $ab=t$ 单调，各至多穿过 $4m_1+4$ 格，含碰角情形。两轴远长于 $m_1$，每格整数点不超过 $(2A/m_1)(3B_1/m_1)$。边界损失 $\le60Z/m_1<\delta Z/2$。内格总点数至多 $2Z$，故一格 $U\times V$ 平均模至少 $\delta/4$，两边长分别 $\asymp\delta A,\delta Z/A$。

写 $K(a,b)=e(R_1(ab))$。先在 $a$ 用 Cauchy–Schwarz，得 $(\delta/4)^2\le\mathbb E_a|\mathbb E_b\beta(b)K(a,b)|^2$。展开 $b,b'$ 后对这对变量再用一次，得到

$$
(\delta/4)^4\le \mathbb E_{b,b'}|\mathbb E_a K(a,b)\overline{K(a,b')}|^2
=\mathbb E_{a,a',b,b'}e(R_1(ab)-R_1(a'b)-R_1(ab')+R_1(a'b')).
$$

把括号内多项式记作 $\mathcal R$。对一维圆周用 Leng 定理 4，取四参数、总度 $d'=2(s-1)$、步数一、观测 $e(t)$、门槛 $(\delta/4)^4/2$。$A\ge P_0$，$Z/A\ge Z^{9/10}$，增大固定 $C$ 就超过所需任意固定 $\delta^{-O_s(1)}$。输出同一个整数 $1\le l_0\ll_s\delta^{-O_s(1)}$。

设局部坐标 $x=o+t$，四轴长度 $N_i$。$l_0\mathcal R(o+t)$ 在 $\prod_i\binom{t_i}{\nu_i}$ 基底的每个非常数系数都是整数加 $O_s(\delta^{-O_s(1)}\prod_i N_i^{-\nu_i})$。乘 $(d'!)^4$ 清分母，整数部分在换幂基、平移回去后仍为整数。对 $x^\kappa$ 只有逐坐标 $\nu_i\ge\kappa_i$ 有贡献，误差额外乘

$$
O_s\left(\prod_i(1+|o_i|)^{\nu_i-\kappa_i}\right).
$$

因 $(1+|o_i|)/N_i\ll\delta^{-1}$，合并后只余 $\delta^{-O_s(1)}\prod N_i^{-\kappa_i}$。读 $a^j b^j$，其余三个角都不含这一单项，$|U||V|\asymp\delta^2Z$。于是 $l=(d'!)^4l_0$ 满足

$$
\|l[n^j]R_1\|_{\mathbb R/\mathbb Z}\ll_s\delta^{-O_s(1)}Z^{-j},\quad1\le j<s.
$$

减回 $jn/q$，原 $R$ 等于常数加分母 $ql$ 的有理多项式加误差 $E(n)$。每次幂的系数误差乘 $(2Z)^j$ 就控制它的总变差。回到原和，按 $ql$ 分班，有理相位恒定，误差相位的总变差至多 $2\pi\operatorname{Var}(E)$。各班的每个前缀仍是 AP，分部求和得

$$
2^{-r}Z\le ql(1+2\pi\operatorname{Var}(E))\max_{P'\subset I}\left|\sum_{P'}a(n)\right|.
$$

右端取 AP 最大值。选出的 $u$ 已完全消失。

### 3. 一次结账

先固定 $s$，从垂直、非交换、共轭各输入选整数 $v,c,w$，再选 $C$ 吞下固定常数和短边条件。每步上界统一为

$$
h\to r=CD^vh\to\lambda=21D^cr\to h'=CD^w\lambda.
$$

至多 $s-1$ 步。设 $b_s=(s-1)(v+c+w)$，$h_{\max}=(21C^2)^{s-1}D^{b_s}h_0$。最后才选最初的 $K_s$，令 $L>K_sD^{b_s}\log(2M/\rho)$ 推出 $\log Z\ge(\log X)/2$ 和 $\log_2\log_2 Z\ge64h_{\max}$。这同时覆盖所有未来的 $\lambda$。末端 $\Delta_X(a)\ge(\rho/16)2^{-h_{\max}}$，B 得证。

若 $\|a\|_{U^s}\ge\eta$，令 $u=\log(2/\eta)$。LSS 定理 1.2 按 Teräväinen 引理 3.9 取门槛 $\eta/2$ 并把观测除以 $\max(1,\|F\|_\infty)$，给 $D,\log(2M/\rho)\ll_s u^{A_s}$。代入 B 得 $E_s=A_s(1+b_s)$。二阶在模 $5X$ 群上由 $\sum|\hat a|^4\gg\eta^4$、$\sum|\hat a|^2\le1$ 得固定维数的线性相关 $\gg\eta^2$，直接取 $E_2=1$。


## 四、AP 端点与 A

令 $Y$ 大于某绝对常数且 $Y\le(\log X)^{1/125}/4$。若有 AP 和模至少 $X/Y$，公差 $q\le2Y$。写 $n=dk$，$d\mid q^\infty$ 表示 $d$ 只含 $q$ 的素因子，$(k,q)=1$。大 $d$ 的代价为

$$
X\sum_{\substack{d\mid q^\infty\\d>Y^{10}}}\frac1d
\le XY^{-5}\prod_{p\mid q}(1-p^{-1/2})^{-1}\ll XY^{-5}q.
$$

$p\ge3$ 时每因子至多 $p$，二单独处理。剩余 $d$ 与 $k$ 互素。条件 $dk\equiv b\bmod q$ 是单位群上的指标，按 $\bar\chi(k)$ 展开各系数模至多一，总质量至多 $q$。区间化为两个前缀。先扔掉长度 $z<X/Y^4$ 的所有前缀，其总代价

$$
2qX\sum_{d\mid q^\infty}\min(Y^{-4},1/d)
\le 2qXY^{-3}\prod_{p\mid q}(1-p^{-1/4})^{-1}\ll XY^{-15/8}.
$$

用的是 $\min(Y^{-4},1/d)\le Y^{-3}d^{-1/4}$，以及除固定有限个素数外每因子 $\le p^{1/8}$。余下前缀按系数模加权的总长度至多 $2qX\sum_{d\le Y^{10}}1/d\ll XY\log(2Y)$。故某个 $z\ge X/Y^4$ 上，$f\bar\chi$ 均值模 $\gg Y^{-2}/\log(2Y)\gg Y^{-4}$。

Halász–Montgomery–Tenenbaum 对普通乘性收缩 $v$ 给

$$
z^{-1}\left|\sum_{n\le z}v(n)\right|\ll (1+\mathcal M)e^{-\mathcal M}+T^{-1/2},
\quad \mathcal M=\min_{|t|\le T}\sum_{p\le z}(1-\Re(v(p)p^{-it}))/p.
$$

取 $T=Y^{10}$。尾项 $Y^{-5}$，若 $\mathcal M>6\log Y$ 则主项 $\ll Y^{-6}\log Y$，矛盾。由 $z\ge X^{1/2}$，补至 $X$ 的代价 $O(1)$。得到 $q_0\le2Y$、角色 $\chi_0$ 和 $|t_0|\le Y^{10}$，至 $X$ 的平方距离 $\le6\log Y+O(1)$。模数与时间都在 $m_0$ 搜索范围内。

$m_0$ 大时取 $Y=\exp(c m_0)$，由 $m_0\le2L+O(1)$ 可让 $Y$ 不超上界且 $6c<1$。大和将推出 $m_0\le6cm_0+O(1)$，故 $\Delta_X(f)\ll e^{-cm_0}$。B 的左端 $\ge c'm_0-O(1)$，解出 $\rho$ 得 nil 界，解出 $\eta$ 得范数界。若 AP 端点仅为 $m_0^{-a}$，左端只剩 $\log m_0$ 量级，这一步确实会丢掉伸缩指数。

### 后面共用的解析估计

令 $\sigma=1+1/\log X$。对完全乘性收缩 $v$，Euler 积取实对数给

$$
\log\left|\sum_{n\ge1}v(n)n^{-\sigma-it}\right|
=\Re\sum_{p\le X}v(p)p^{-1-it}+O(1).
$$

二次以上项绝对收敛，权差由 $\sum_{p\le X}(\log p)/p\ll\log X$ 控制，尾部由 Chebyshev 分部求和后只需 $\int_X^\infty u^{-\sigma}du/\log u=O(1)$。非主角色截至 $q(2+|t|)$，周期剩余和 $\le q$，故 $|L(\sigma+it,\chi)|\ll\log(2q(2+|t|))$。对 $\zeta$ 分离积分主项后，同理得 $|t|\ge1$ 时 $\ll\log(2+|t|)$，$|t|\le1$ 时 $\ll\min(\log X,1/|t|)$。

大时间还要更强的估计。Ford 的 Hurwitz 界在实部一给 $\zeta(1+it,a/q)-(a/q)^{-1-it}\ll(\log |t|)^{2/3}$，$|t|\ge3$。按剩余类乘 $q^{-1-it}\chi(a)$ 求和，奇异项至多 $\sum_{a\le q}1/a$。在 $1\le\Re z\le2$、$|\Im z-t|\le|t|/2$ 上对 $L(z,\chi)\exp((z-1-it)^2)$ 用最大模原理。$|t|\ge6$ 时无极点，右边有界，水平边截断得 $O(1+\log(q(2+|t|)))$ 再乘高斯衰减。剩余有界高度直接截断。因此

$$
|L(\sigma+it,\chi)|\ll\log(2q)+(\log |t|)^{2/3}\quad(|t|\ge4).
$$

## 五、前两个陷阱

### 陷阱一，均值给出指数的上限

取 $z=e(\alpha)$，$\alpha$ 固定、充分小而非零。$z^{\Omega(n)}$ 的 Dirichlet 级数提出 $\zeta(w)^z$，余积一次项抵消，在 $\Re w>1/2$ 局部绝对收敛。Selberg–Delange 给

$$
\mathbb E_{n\le X}z^{\Omega(n)}
=(\log X)^{z-1}
\left(\frac1{\Gamma(z)}\prod_p\frac{(1-1/p)^z}{1-z/p}
+O(1/\log X)\right).
$$

主系数在一附近非零。与一的平方距离为 $(1-\Re z)L+O(1)$。还需排除最小化让距离坍缩。$4\le|t|\le X^2$ 时用上一节大时间界，角色扭转距一平方至少 $L/3-O(1)$。非主角色且 $|t|\le4$ 用周期界。主角色且 $(\log X)^{-1/2}\le|t|\le4$ 用 $\zeta$ 界，删坏素数损失 $O(\log(2+L))$，下界 $L/2-O(\log(2+L))$。取 $\alpha$ 足够小，三角不等式排除这几支。

剩下主角色和更小时间，$p\mid q$ 时 $\Re(zp^{-it})>0$，删去无益。有效素数定理分部求和，把 $\sum_{p\le X/2}p^{-1-it}$ 的虚部化成有界正弦积分加 $O(1)$。实部至多素数调和和，故 $m=(1-\cos(2\pi\alpha))L+O(1)$。范数至少是均值模的常数倍，即 $\gg_s e^{-m}$。统一的超线性指数因而不可能。

### 陷阱二，固定幂带可能完全漏掉支撑

带内素数取零，带外取一，完全乘性延拓，则支撑恰是避带集，计数为 $\sum_{d\mid\prod_{\mathcal P}p}\mu(d)\lfloor X/d\rfloor$。对固定 $0<a<b\le1$ 的 $(X^a,X^b]$，极限密度为

$$
\sum_{j=0}^{\lfloor1/a\rfloor}\frac{(-1)^j}{j!}
\int_{\substack{a<t_i\le b\\\sum t_i\le1}}\prod_i\frac{dt_i}{t_i}.
$$

理由是容斥到此自动截断。乘积 $\le X^{1-\epsilon}$ 时取整误差除以 $X$ 后至多为倒数权乘 $X^{-\epsilon}$。余下薄层用倒数权控制，Mertens 给坐标 $t=\log p/\log X$ 的极限测度 $dt/t$，重复素数对角质量趋零，再令 $\epsilon\downarrow0$。$a\ge1/2$ 得 $1-\log(b/a)$，$b=1$ 得 Dickman 密度 $\rho_{\rm D}(1/a)$。若一直筛掉至 $X^b$ 的所有小素数，固定 $0<b<1$ 时则为 Buchstab 主项 $X\omega_{\rm B}(1/b)/(b\log X)$。

普通乘性允许 $u(p)=0,u(p^2)=1$，这就是第二节平方误差的来历。支撑比例 $\lambda$ 时只看一个顶点可得 $\|u\|_{U^s}\ll_s\lambda^{1/2^s}$。子区间指标的实际量级 $\lambda^{(s+1)/2^s}$ 在 $s\ge4$ 可远大于 $\sqrt\lambda$。不能凭一般 $L^2$ 界跳过拆分。

## 六、粗数校准与 C

### 1. 模型的选择

令 $Y=(\log X)^{10^{-6}}$，$y=4Y$，$W=\exp(L^3)$。小 $X$ 可用零模型增大常数。若 $\Delta_X(f)\le1/Y$ 也取零。否则在 $q_0\le2Y,|t_0|\le Y^{10}$ 内最小化第四节至 $X$ 的素数和，得到平方距离 $\le6\log Y+O(1)$。令 $R(k)=1_{P^-(k)>y}$，$R(1)=1$。完全乘性 $b$ 在素数上取 $R(p)f(p)\bar\chi_0(p)$。在 $|t|\le\log X$ 最大化 $|\sum b(n)n^{-\sigma-it}|$，取一个最大点 $\tau$。绝对一致收敛保证连续。

在 $S=\{y<p\le X\}$ 上用 Euler 对数比较 $t_0,\tau$，得 $\mathbb D_S(f,\chi_0n^{i\tau})^2\le6\log Y+O(1)$。三角不等式给 $\mathbb D_S(1,n^{i(\tau-t_0)})^2\le24\log Y+O(1)$。若 $1\le|\tau-t_0|\le2\log X$，由 $\zeta$ 界下界为 $L-O(\log(2+L))$，与 $24\log Y=24\cdot10^{-6}L$ 矛盾。故 $|\tau|\le Y^{10}+1\le2Y^{10}$。

每个 $n=dk$ 唯一拆为 $P^+(d)\le y<P^-(k)$，约定一同时光滑且粗糙。设

$$
 B=\frac{\sum_{k\le X}R(k)f(k)\bar\chi_0(k)k^{-i\tau}}{\sum_{k\le X}R(k)},
\qquad f_{\rm pret}(dk)=f(d)B\chi_0(k)k^{i\tau}.
$$

分母至少一，$|B|\le1$。去掉标量后每个素数幂各自赋值，故仍普通乘性。

### 2. AP 归约

公差 $q>y$ 时总误差至多 $2(X/y+1)$。其余 $q$ 的素因子都被 $R$ 排除。Rankin 给光滑部 $d>W$ 的总数至多

$$
 XW^{-1/\log y}\prod_{p\le y}(1-p^{-1+1/\log y})^{-1}
 \ll X\log y\, e^{-L^3/\log y}\ll Xe^{-cL^2}.
$$

积取对数，比 Mertens 仅多 $O(\sum_{p\le y}(\log p)/(p\log y))=O(1)$ 和有界高次项。固定 $d\le W$，把单位群条件按 $\bar\psi\bmod q$ 展开，系数总模至多 $q$。长度 $z<X/W^2$ 的前缀共损失 $O(qX/W)$。对其余 $X/W^2\le z\le X$ 只需

$$
\sum_{k\le z} R(k)(f(k)-B\chi_0(k)k^{i\tau})\bar\psi(k)
\ll z(\log X)^{-1/20}.\tag{粗前缀}
$$

合回时乘 $q\sum_{d\ {\rm smooth}}1/d\ll y\log y$，仍小于所需。

### 3. 角色不同

把两个角色提升到最小公倍模数。若 $\chi_0\bar\psi$ 非主，对 $|t|\le\log X$，时间差 $\le2\log X$。周期界给 $|L(\sigma+i(t-\tau),\chi_0\bar\psi)|\ll\log(2qq_0(2+|t-\tau|))$。取对数并扣掉小素数，在 $y<p\le z$ 上两扭转的平方距离至少 $L-O(\log(2+L))$。用三角不等式先开方再减 $\sqrt{6\log Y+O(1)}$，平方后仍 $\ge L/2$。故 $Rf\bar\psi$ 与 $R\chi_0\bar\psi n^{i\tau}$ 分别用 $T=\log X$ 的 Halász 均值界，各得 $O((1+L)e^{-L/2})$，标量 $B$ 在外面乘回。

### 4. 角色相同

若乘积为主，粗数上两角色相同。记 $g=Rf\bar\chi_0$。$b$ 的负对数导数系数是 $b(n)\Lambda(n)$，故满足 GHS 的 $\mathcal C(1)$。定理 1.5 以**同一个 $X$ 的最大点**比较 $X$ 与 $X/w$ 的归一化和，归一化分母是端点的 $1+i\tau$ 次幂。对 $1\le w\le W^4\le X^{1/3}$ 误差

$$
\ll \left(\frac{\log w+L^2}{\log X}\right)^{1-2/\pi}
 \log\frac{\log X}{\log(ew)}\ll E=(\log X)^{-1/3}.
$$

因为 $1-2/\pi>1/3$，固定的 $L$ 幂都能吸收。因此在 $v\ge X/W^4,\ v\le X$ 有

$$
\sum_{n\le v}b(n)=C_0v^{1+i\tau}+O(vE),\quad
C_0=X^{-1-i\tau}\sum_{n\le X}b(n).
$$

$R$ 也完全乘性且非负，最大点可取零，同范围有 $\sum_{n\le v}R(n)=C_Rv+O(vE)$，$C_R=X^{-1}\sum_{n\le X}R(n)$。

不能直接把普通乘性 $g$ 当作 $b$。局部级数乘 $1-b(p)T$ 得 $h(p^j)=g(p^j)-b(p)g(p^{j-1})$，延拓后 $g=b*h$。$h(p)=0$，$|h(p^j)|\le2$，故 $\sum|h(n)|n^{-3/4}\le\prod_p(1+2p^{-3/2}/(1-p^{-3/4}))\ll1$。截掉 $d>W$ 代价 $O(vW^{-1/4})$，主项尾同样。若 $v\ge X/W^3$，保留项 $v/d\ge X/W^4$，故

$$
G(v)=\sum_{n\le v}g(n)=C_1v^{1+i\tau}+O(vE),\qquad
C_1=C_0\sum_{d\ge1}h(d)d^{-1-i\tau}.
$$

置 $v_0=X/W^3$，$E_1=(1+|\tau|)(1+L^3)E$。对 $z\ge X/W^2$ 有 $v_0/z\le1/W$。逐行分部求和，

$$
\begin{aligned}
\sum_{n\le z}g(n)n^{-i\tau}
 &=G(z)z^{-i\tau}+i\tau\int_{v_0}^z G(v)v^{-1-i\tau}dv+O(v_0)\\
 &=C_1z+i\tau C_1(z-v_0)+O(v_0+(1+|\tau|)zE)\\
 &=(1+i\tau)C_1z+O(zE_1).
\end{aligned}
$$

在 $z=X$ 左边恰是 $XBC_R$。反向扭转 $R$ 的前缀得

$$
\sum_{n\le z}R(n)n^{i\tau}
=C_Rz^{1+i\tau}-i\tau C_R\frac{z^{1+i\tau}-v_0^{1+i\tau}}{1+i\tau}
+O(zE_1)=\frac{C_Rz^{1+i\tau}}{1+i\tau}+O(zE_1).
$$

乘 $B$，用 $BC_R=(1+i\tau)C_1+O(E_1)$，两主项相消。这里只除以模至少一的 $1+i\tau$，没有除以趋小的 $C_R$。$|\tau|\le2Y^{10}$ 保证 $E_1\ll(\log X)^{-1/20}$。粗前缀得证。最后对 $(f-f_{\rm pret})/2$ 用 B，系数质量 $\le(1+|B|)/2$，而 $\log Y=10^{-6}L$，得 C。

### 5. 陷阱三，跳变

完全乘性取 $f(p)=1$ 至 $X^{1/10}$，其上取 $-1$。距离一平方趋于 $2\log10$。若最大素因子 $>X^{9/10}$，余因子 $<X^{1/10}$，故该点为 $-1$。此大素数唯一，求和 $\sum\lfloor X/p\rfloor$ 除以 $X$ 后趋于 $\log(10/9)$。因而减一后均值模至少 $2\log(10/9)-o(1)$。

本例可直接指定 $q_0=1,t_0=0$ 走非零模型支。比较 Euler 积得 $\sum_{y<p\le X}(1-\cos(\tau\log p))/p=O(1)$。补齐小素数只付 $O(1+\log\log y)$。已知 $|\tau|<1$，由小时间 $\zeta$ 界得 $|\tau|\ll(\log y)^{O(1)}/\log X$。$d\le W,n\ge X/W$ 时 $f(d)=1$，$|Bk^{i\tau}-BX^{i\tau}|\le2|\tau|L^3$。其余点比例 $O(e^{-cL^2})$，用支撑范数界。再由 AP 结论将常数换成样本均值，得到 $\|f-\mathbb E_{[X]} f\|_{U^s[X]}\ll_s e^{-c_sL^{1/E_s}}$。此例排除自动减一。一般模型须同时记住小素数幂与粗部均值，这里并未证明模型唯一。


## 七、短窗与第四个陷阱

取整数起点 $X\le x\le2X$，$I=(x,x+H]$，$1\le H\le X$。

**一阶。** 取 $2\le H\le\sqrt X$，$0<\delta<10^{-3}$，$0<\nu<1/3-2/(3\pi)$。Matomäki–Radziwiłł II 定理 1.7 给出的主项是

$$
\left(H^{-1}\int_x^{x+H}v^{it_f}dv\right)
\left(X^{-1}\sum_{X<n\le2X} f(n)n^{-it_f}\right),\quad |t_f|\le X.
$$

前因子模至多一，后因子拆两个前缀再用时间 $X$ 的 Halász。总时间 $\le2X\le X^2$，两段素数范围都包含 $p\le X/2$，得 $O(e^{-m/2})$。于是除 $O_\nu(X(H^{-\delta/15}+X^{-c\delta^4}))$ 个起点外，

$$
\|f\|_{U^1(I)}\ll_\nu\delta+\frac{\log\log(3H)}{\log H}
+(\log X)^{-\nu/36}+e^{-m/2}.
$$

$H\to\infty$ 可最终取 $\delta=(\log H)^{-1/8}$。更长窗按 $\lceil H/\lfloor\sqrt X\rfloor\rceil$ 近等分，至多两种长度，均 $\asymp\sqrt X$。在 $X,2X$ 两尺度覆盖起点，第二尺度总时间 $\le4X\le X^2$。若每个偏移的坏起点比例 $\ll E$，平均坏块长度占比也 $\ll E$，Markov 给除 $O(X\sqrt E)$ 起点外只添 $O(\sqrt E)$。

**高阶正面。** 令 $J=1+\log(3X/H)$，$u=\log(2/\eta)$。在 $[3X]$ 重做第四节，所得模数 $\le(\log(3X))^{1/125}/2\le Q_X$，时间 $\le X^2$，故 $\Delta_{3X}(f)\ll e^{-cm}$。窗中 nil 测试若有 $\eta H$，在 B 的门槛变为 $\eta H/(3X)$，于是

$$
m\ll_sD^{b_s}(\log(2M/\eta)+J).
$$

若 $\|f\|_{U^s(I)}\ge\eta$，先在窗内用 LSS，得 $m\ll_s u^{A_sb_s}(u^{A_s}+J)$。二阶由线性频率得 $m\ll u+J$。若 $J\le c_sm^{1-\epsilon}$，则 $u^{E_s}\gg_s m$ 或 $u^{A_sb_s}\gg_s m^\epsilon$，均给 $\exp(-c_{s,\epsilon}m^{\epsilon/E_s})$ 量级。$s>2$ 且 $J\le K m^{1/(1+b_s)}$ 时试代 $u=\kappa m^{1/E_s}$，取 $\kappa$ 使 $C_s(\kappa^{E_s}+K\kappa^{A_sb_s})<1$，便保住 A 的指数。二阶只需 $J\le cm$ 且 $c$ 足够小。

**陷阱四，同一函数打破所有窗口。** $s\ge3$，$H\le C X^{1-2/s}$，取 $f_X(n)=n^{2iX^2}$。对任意候选，$u=2X^2-t\in[X^2,3X^2]$。第四节大时间界取对数给 $\Re\sum_{p\le X/2}\bar\chi(p)p^{-1+iu}\le(2/3)L+O(1)$，故 $m\ge L/3-O(1)$。然而在每个窗中对 $2X^2\log(x+h)$ 作弧度制 Taylor 展开，至 $s-1$ 次的余项在 $h\le\gamma H$ 时至多

$$
\frac{2X^2}{s}(h/x)^s\le2(\gamma C)^s/s.
$$

选固定 $\gamma$ 使其小于 $0.1$。不能从子段直接断言全窗范数大。取 $l=\lfloor\gamma H/2\rfloor$，在模 $5H$ 上用三角权 $w=l^{-1}1_{[l]}*1_{[l]}$，这里是未归一的加法卷积。支撑在 $[2,2l]$，质量 $l$，归一 Fourier 系数绝对值和由 Parseval 恰为 $(5H/l)\sum|\widehat{1_{[l]}}|^2=1$。除去 Taylor 相位后加权和实部 $\ge l\cos(0.1)$，故有一个线性频率保留同样大的全窗和。$\gamma H<4$ 用单点权即可。线性频率加回多项式，得固定复杂度圆周相关和 $\|f_X\|_{U^s(I)}\gg_{s,C}1$。若 $H=o(X^{1-2/s})$，全窗余项一致趋零，逐立方体得范数趋一。

**指定窗口另有障碍。** 对固定 $0<\theta<1$、$H=\lfloor X^\theta\rfloor$ 以及预先指定的窗，取 $Q=H\sqrt{\log X}$。小素数幂对全窗整数乘积的对数贡献至多

$$
H\sum_{p\le Q}\frac{\log p}{p-1}+O(\pi(Q)\log(3X))
=(\theta+o(1))H\log X.
$$

每个幂至多有 $H/p^j+1$ 个倍数。总贡献至少 $H\log X$，单点至多 $\log(3X)$，故至少 $(1-\theta-o(1))H$ 个点各有一枚大于 $Q$ 的私有素数。从 $f_X$ 出发分别修改这些素数值，使每个选中点都为 $+1$ 或都为 $-1$，若有高幂就取相应单位根。两和相减消去其余项，至少一和的模达到选中点数。每个候选平方距离的变化至多 $2H/Q$。此法甚至适用于二阶，但函数依赖指定窗口，不能据此反驳几乎处处。

**Type B 的开放范围。** $H=X^\theta$、$s(1-\theta)<2$ 时，MRTTZ 定理 1.5 在固定门槛下给出的 $C(X/H)^s$ 最终落在 $X^2$ 内，素数上限的对数与 $\log X$ 成固定比例，补回只花 $O(1)$。这里可引用定性结论，本文未得到同口径的一般定量率。降低门槛时还要留出随门槛变化的时间因子。命题 5.2 单独要求 $QX/H<A<H/Q$，逼出 $H>Q\sqrt X$。即使 $\theta>1/2$，可用带的调和质量至多 $\log(\theta/(1-\theta))+o(1)$。小于 $X^{1-\theta}/2$ 的素数生成的光滑数有固定正密度，完全避带。双计数表明窗口平均密度与二分长段密度只差 $O(H/X)$。只给子带改权不能处理这些点，尚需多小因子卷积估计或跨窗传播的定量控制。

## 八、相位引理和七个推论

### 有效相位引理

若 $v(p)=e(\alpha)$，$|\alpha|\le1/2$，则 $m_0(v;X)\ge c\alpha^2L-C$。下面只搜 $|t|\le\log X$，完全不需要 Siegel 的无效小幂界。

取 $V=\exp(\sqrt{\log X})$。在 $u\ge V$、$q\le Q_X$ 时，经典带例外实零项的角色素数定理对 $\sum_{p\le u}\chi(p)\log p$ 给出主角色主项、可能的 $-u^\beta/\beta$ 及有效误差 $O(u e^{-c\sqrt{\log u}})$。诱导删素数代价 $\le\log q$，素数幂代价 $O(\sqrt u\log^2 u)$。若实本原角色的导子为 $r$（即 conductor），二次域类数公式给 $L(1,\chi^*)\gg r^{-1/2}$，实二次域的调整子有绝对正下界，虚二次域单位数至多六。实轴 $1-1/\log(2r)\le\sigma'\le1$ 上截到 $r$，前段 $\sum_{n\le r}(\log n)n^{-\sigma'}\ll\log^2(2r)$，后段用周期和 $\le r$ 分部求和同阶。中值定理给

$$
1-\beta\gg r^{-1/2}/\log^2(2r),\qquad
(1-\beta)\sqrt{\log u}\gg(\log X)^{1/4-1/250}/(1+L)^2.
$$

实零更远时自动满足。因此例外项也吸收。非主角色在 $V<p\le X/2$ 上分部求和，乘 $p^{-1-it}$ 后误差 $\ll(1+|t|)(1+\log X)^2 e^{-c\sqrt{\log V}}\ll1$。主角色且 $|t|\ge1/\log V$，主积分 $\int_{\log V}^{\log(X/2)}e^{-itu}du/u$ 分部积分得 $O(1)$。这两支平方距离单靠此带就 $\ge L/2-O(1)$。主角色更小时间时换到

$$
\exp((\log X)^{1/8})<p\le\exp((\log X)^{1/4}).
$$

这些素数全大于 $q$，相位变化至多 $(\log X)^{-1/4}$，调和质量 $L/8+O(1)$。用 $1-\cos(2\pi\alpha)\ge8\alpha^2$ 即得引理。

### 推论 1 与 2，幂零旋转和移动 AP

1. 固定流形与 Lipschitz 观测，$z=h\Gamma$，$g^nh$ 的一阶差分恒定。归一化观测后，A 给 $X^{-1}|\sum_P f(n)F(g^nz)|\ll_{s,D,M}e^{-c_{s,D}m_0}$。$\mu,\lambda$ 在素数上均取 $-1$，由相位引理得有效负对数幂。范围限于这样的系统。
2. $P=b+q[K]\subset[X]$。索引测试的轨道按 Taylor 形式写为 $\prod_{j=s-1,\ldots,0}g_j^{\binom nj}$，$g_j\in G_j$。用指数映射取实幂，代入 $(n-b)/q$。每因子 $i\le j$ 阶差分在 $G_j\subseteq G_i$，更高差分消失，滤过多项式乘积仍为多项式。用 A 或 C，再乘 $X/K$ 改分母，得到索引 nil 界。索引范数先在 $[K]$ 用逆定理再作同一代入，得 D 的逆界，$J=1+\log(X/K)$，左边换为 $m_0$，归一化差 $(f-f_{\rm pret})/2$ 则换为 $L$。

### 推论 3 至 5，两变量计数

固定 $k\ge2$，$x,d$ 独立均匀取自 $[N]$，$X=kN$，$n_j=x+jd$，$0\le j<k$。记

$$
\mathcal A=\mathbb E_{x,d\in[N]}w(d)\prod_{j<k}v_j(n_j),\qquad |w|,|v_j|\le1.
$$

**3.** 若第 $i$ 槽为乘性 $f$，则 $|\mathcal A|\ll_k e^{-c_km_0(f;X)^{1/E_k}}$。由 Bertrand 取 $4kN<p<8kN$，在 $\mathbb F_p^2$ 零延拓。$w,v_0$ 从 $[N]$ 延拓，其他槽从 $[X]$ 延拓。无绕回，分母改动 $(p/N)^2=O_k(1)$。

对除目标外的 $k$ 个线性型依次取核中非零向量 $e_j$。平移基点 $z\mapsto z+t e_j$ 后平均，当前型的所有旧副本都不变。对基点和旧增量用 Cauchy–Schwarz，去掉这些副本，平方后两份平移参数相减给独立新增量。做完 $k$ 次，目标型 $A$ 的各步 $t_jA(e_j)$ 都独立均匀，因为型两两独立。开 $2^k$ 次方，得 $|\mathcal A|\ll_k\|v_i\|_{U^k(I_i)}$。特别注意 $I_0=[N]$，$i>0$ 才用 $I_i=[X]$。目标为零号槽时用推论 2，$J=1+\log k$ 为常数，其余用 A。这样不需要假设截断后范数单调。

**4.** 若每个 $v_j=f_j$ 都乘性，在同一尺度 $X$ 构造各自模型。依次替换，差分槽除以二，其余槽模仍至多一。上段计数不等式与 C、推论 2 控制每项，求和得整体误差 $\ll_k e^{-c_kL^{1/E_k}}$。没有固定公差的结论。

**5.** 对固定 $b\ge2$，每个条件 $\Omega(n_j)\equiv r_j\bmod b$ 展成 $b^{-1}\sum_{h\bmod b}e(h(\Omega(n_j)-r_j)/b)$。全零向量给 $b^{-k}$。任一非零向量有一槽频率距整数至少 $1/b$，相位引理与推论 3 给误差 $O_{k,b}(e^{-c_{k,b}L^{1/E_k}})$。$\omega$ 的相位普通乘性且素数值相同，结论照用。

### 推论 6，联合局部极限的逐项核算

目标是对全部 $\mathbf a\in\mathbb Z^k$ 一致的绝对误差

$$
 L^{k/2}\Pr(\Omega(n_j)=a_j\ \forall j)
 =(2\pi)^{-k/2}\exp\left(-\sum_j(a_j-L)^2/(2L)\right)
 +O_k(L^{-1/3}).\tag{7}
$$

**第一步，换元。** 令 $t_j=2\pi\sqrt L\,\alpha_j$，$y_j=(a_j-L)/\sqrt L$，$\phi(t)=\mathbb E\exp(i\sum t_j(\Omega(n_j)-L)/\sqrt L)$。整数格正交性把左端写成

$$
(2\pi)^{-k}\int_{[-\pi\sqrt L,\pi\sqrt L]^k}\phi(t)e^{-it\cdot y}\,dt.
$$

取 $T=(\log L)^{2E_k+2}$。若 $\|t\|_\infty>T$，只挑最大槽，另几槽仍可任意。相位引理给该槽 $m_0\ge c'\|t\|_\infty^2-C$，推论 3 给 $|\phi|\ll_k e^{-c_k\|t\|_\infty^{2/E_k}}$。即使乘 $O_k(L^{k/2})$ 体积，尾部仍小于 $L^{-10k}$。高斯在小盒外的尾部也满足此界。

**第二步，去掉大素数和重复幂。** 盒内令 $r=\lfloor L^{1/8}\rfloor$，$z=N^{1/(10r)}$。每槽每整数原像至多 $N$，故 $\Pr(p^a\mid n_j)\le\lfloor kN/p^a\rfloor/N\le k/p^a$。丢掉因素的平均个数

$$
\ll_k\sum_{z<p\le kN}1/p+\sum_p\sum_{a\ge2}p^{-a}\ll_k\log L.
$$

置 $Z_p=L^{-1/2}\sum_{j<k}t_j(1_{p\mid n_j}-1/p)$，$S=\sum_{p\le z}Z_p$。用 $\sum_{p\le z}1/p=L+O(\log L)$ 换中心，连同删除误差，$|\phi-\mathbb E e^{iS}|\ll_k T\log L/\sqrt L$。

**第三步，CRT。** 每个素数独立抽一对均匀剩余类 $(x_p,d_p)$，同一素数下所有槽共用该对。对应量加星。展开 $S^a$，$1\le a\le2r$。每个有序素数元组的不同素数之积 $q\le z^{2r}=N^{1/5}$。一坐标模 $q$ 每类计数误差至多一，总变差至多 $q/N$，两坐标至多 $2q/N$。均匀对由 CRT 恰给独立素数模型。每个积模至多 $(kT/\sqrt L)^a$，元组至多 $z^a$，故

$$
|\mathbb E S^a-\mathbb E(S^*)^a|
\ll N^{-4/5}(2kTz)^{2r}\ll_k N^{-1/2}.
$$

最后一步用 $2r\log(2kT)=o(\log N)$。重复素数只在模数乘积里出现一次。

**第四步，Bernstein 控余项。** $Z_p^*$ 中心化，模至多 $B_0=kT/\sqrt L$，方差至多 $k^2T^2/(pL)$。总方差 $V_0\ll_k T^2$。若 $t=0$ 直接结束，否则 Bernstein 给尾界

$$
2\exp(-v^2/(2(V_0+B_0v/3)))\le 2e^{-cv^2/V_0}+2e^{-cv/B_0}.
$$

对 $2rv^{2r-1}dv$ 积分，两项至多 $2(CV_0)^rr!$ 与 $2(CB_0)^{2r}(2r)!$。开根得 $\|S^*\|_{2r}\ll_k T(\sqrt r+r/\sqrt L)$。真实模型用第三步偶矩上界。实变量 $e^{iu}$ 展到 $2r-1$ 阶余项至多 $|u|^{2r}/(2r)!$，低阶系数绝对值和至多 $e$。两特征函数差

$$
\ll_k N^{-1/2}+(C_kT/\sqrt r)^{2r},
$$

对固定 $k$ 小于任意给定负 $L$ 幂。

**第五步，协方差。** $p>k$ 时不同槽行列式 $j'-j$ 模 $p$ 非零，故两槽独立。无需同一素数下全部槽共同独立。大素数贡献 $\|t\|_2^2\sum_{k<p\le z}(1/p-1/p^2)/L$，小素数共 $O_k(T^2/L)$。因此

$$
V_0=\|t\|_2^2+O_k(T^2\log L/L),\quad
\sum_{p\le z}\mathbb E|Z_p^*|^3\le B_0V_0\ll_k T^3/\sqrt L.
$$

逐素数比较同方差中心高斯，常数、一次、二次项相同。高斯三阶绝对矩为方差的 $3/2$ 次幂乘常数，由 Hölder 控于原三阶绝对矩。逐项望远镜，乘积中其他因子模至多一。故 $\mathbb E e^{iS^*}$ 距 $e^{-\|t\|_2^2/2}$ 至多 $O_k(T^3/\sqrt L+T^2\log L/L)$。

**第六步，反演。** 盒内所有误差乘 $(2T)^k$，加两尾得 $O_k(L^{-1/2}(\log L)^{O_k(1)})=O_k(L^{-1/3})$。逐坐标积分高斯给 $(2\pi)^{k/2}e^{-\|y\|_2^2/2}$，再乘 $(2\pi)^{-k}$ 得 (7)。平移因子模恒为一，误差才对全格一致。极端尾部没有相对误差保证。

### 推论 7，水平集里的和积

完全乘性 $u$ 取 $b$ 次单位根，$m'=\min_{1\le h<b}m_0(u^h;X)$。指定 $u(d)$ 和各 $u(n_j)$ 的根值，展开每个指标 $b^{-1}\sum_{h<b,h\ge0}(u(n)\bar\zeta)^h$。任一 $n_j$ 频率非零用推论 3，只有 $d$ 非零用第四节 $\Delta_X$ 界乘 $X/N=k$。命中比例为 $b^{-(k+1)}+O_{k,b}(e^{-c_k(m')^{1/E_k}})$。另指定 $u(xd)$ 时，值等于前两根之积则不改计数，否则为零。取 $u=e(\Omega/b)$，指定所有 $n_j$ 取同一根、$d$ 取一，相位引理保证正比例，$xd$ 也在同一水平集。排除任一参数有界只去掉 $O(N)$ 对。

## 九、输入、复核与形式化边界

| 纸面输入 | 使用位置 |
| --- | --- |
| [Leng–Sah–Sawhney 定理 1.2、定义 3.4](https://arxiv.org/pdf/2402.17994)；[Teräväinen v2](https://arxiv.org/pdf/2610.03707v2) 引理 3.9、3.10，定义 4.1(ii)，命题 5.2，(7.12)–(7.13) | 规范化、垂直商、矩、降步与共轭 |
| [Leng 定理 4、附录 B](https://arxiv.org/pdf/2312.10772)；[Green–Tao–Ziegler 引理 B.9](https://arxiv.org/pdf/1009.3998)；[Green–Tao 的滤过多项式演算](https://arxiv.org/abs/0709.3562) | 四变量系数、度量、移动索引 |
| [Granville–Soundararajan 第 1192 页](https://doi.org/10.4153/CJM-2003-047-0)；[Granville–Harper–Soundararajan 定理 1.5](https://arxiv.org/pdf/1706.03749) | Halász 约定中的时间参数缩半，粗部慢变 |
| [MR II 定理 1.7](https://arxiv.org/pdf/2007.04290)；[MRTTZ 定理 1.5、4.3](https://arxiv.org/pdf/2007.15644)；[Khale (2.4) 所引 Ford 定理 1](https://arxiv.org/pdf/2210.06457) | 一阶短窗、定性比较、大时间反例 |
| Davenport《Multiplicative Number Theory》第 6、14、18、20 章；Tenenbaum《Introduction to Analytic and Probabilistic Number Theory》I.1、II.5、III.5–6 | 类数、带实零项的素数定理、Mertens、Selberg–Delange、光滑数与粗数 |
| Tao–Vu《Additive Combinatorics》；Hardy–Wright《An Introduction to the Theory of Numbers》；Boucheron–Lugosi–Massart《Concentration Inequalities》第 2 章 | Gowers–Cauchy–Schwarz、Bertrand、Bernstein |

[脚本](scripts/verify.py) 的参数例只验证代数，$1/26,1/48$ 不是认证指数。程序对 $e(\Omega/12)$ 存两倍和在 $\mathbb Z[\sqrt3]+i\mathbb Z[\sqrt3]$ 中的坐标，距离列只取平凡候选。$N=10^5$、闭带 $[17,43]$ 时避带 73894 个，恢复指数至少二的值后支撑有 74834 个。跳变试验用整数 $p^{10}\le N$，二、三阶立方体数分别 $(2N^3+N)/3,(N^4+2N^2)/3$。对实向量，二阶分子为 $\sum_h(\sum_i v_iv_{i+h})^2$，三阶把每个差分向量的二阶分子相加。整数打包提取中心系数，用四个短向量逐立方体对照。另测普通卷积、平移四角和含小素数重合的 CRT 矩。详见[逐字节日志](scripts/verify.log)。

Lean 4 可先实现有限立方体、带内命中计数、整数预算和局部卷积。再处理 CRT、AP 单位群拆分和 Taylor 余项。定量 Mal'cev 几何、LSS、Leng、Teräväinen 降步和 GHS 慢变需要各自的精确接口及证明。这里没有 Lean 工程、编译记录或公理审计。有限重放无法替代这些输入，也没有解决固定公差 Elliott、单个 Goldbach 目标或 Type B 的一般定量短窗问题。

