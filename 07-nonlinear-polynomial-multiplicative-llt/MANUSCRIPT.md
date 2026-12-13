# 多项式位移中的乘性相关与联合 Erdős–Kac 局部极限

**纸笔推理手稿 · OurGoldbachProofs · 2026 年 12 月**

## 一、在平方根长度上先做一个反向试验

先把三个点写在纸上。

```math
 \underbrace{x,\quad x+y}_{\text{相距至多 }\sqrt N},\qquad x+y^2,
 \qquad 1\le x\le N,\quad 1\le y\le\sqrt N.
```

在 $`x\asymp N`$ 时，$`\log(x+y)-\log x`$ 只有 $`O(N^{-1/2})`$。当 $`y\asymp\sqrt N`$ 时，$`\log(x+y^2)-\log x`$ 却与 $`1`$ 同阶。试把转速 $`(\log N)^2`$ 乘进这两个差。前一个角度仍趋零，后一个已经可以绕很多圈。如果第一槽放一个转动，第二槽放它的复共轭，第三槽放 $`1`$，就几乎看不到前两个因子在长区间上的振荡。这里说的快与慢只指槽与槽之间的相对运动。三个点同时平移并不会改变它们的差。

这个试验把问题分成三层。

1. **F1，单槽消去。** 指定一槽放乘性函数，其他槽和步权可以任意配合它。仅知道它远离低转速的乘性转动，够不够使平均趋零？判断时要说明允许的转速上限。
2. **F2，同时替换。** 为每个乘性函数预先造一个模型，独立于其他槽。将多个槽同时换掉，希望误差趋零。若模型把慢槽在短段内的相位一起抹去，上述试验会丢掉整项主项。
3. **F3，联合点概率。** 若只关心各槽素因子个数，Fourier 反演用到的乘性函数在每个素数上都取同一个值。这个限制很强。即使允许转速高达 $`X^2`$，一个远离零的频率仍会留下足够的距离。于是 F1 里较弱的距离就能解决 F3。

先给结论的适用图景。表中“原模型”均指下文按同一个环境长度构造的全局模型。

| 位移列表 | 短时间距离 $`m_0`$ 可控制的槽 | 原模型可替换的槽 | 本文的联合局部极限 |
| --- | --- | --- | --- |
| $`(0,P)`$，$`P`$ 非常数 | 两槽 | 两槽 | 成立 |
| $`(0,y,y^2)`$ | $`y^2`$ | $`y^2`$ | 成立，低次槽改用 $`m`$ |
| $`(0,y^2,2y^2)`$ | 全部 | 全部 | 成立，调用配套稿高阶界 |
| $`(0,y^2,y^2+y)`$ | $`0`$ | $`0`$ | 成立，先减 $`y^2`$ |
| $`(0,y^3,y^3+y^2,y^3+2y^2+y)`$ | $`0`$ | $`0`$ | 这里没有推出，也没有反例 |

## 二、记号、支撑与待证的量词

固定整数 $`k\ge1`$，令 $`P_0=0,P_1,\ldots,P_k\in\mathbb Z[y]`$ 两两不同、常数项零，$`D=\max\deg P_i\ge1`$，$`h=k+1`$，$`M=\lfloor N^{1/D}\rfloor`$，$`N`$ 为正整数。记

```math
 n_i=x+P_i(y),\quad A_w(v)=\frac1{NM}\sum_{x\in[N],\,y\in[M]}w(y)\prod_{i=0}^k v_i(n_i),
 \quad L=\log\log N,\quad X=C_0N,
```

记 $`[U]=\{1,\ldots,\lfloor U\rfloor\}`$，$`e(t)=\exp(2\pi it)`$，所有对数取自然底。将常数定为

```math
 C_0=16+2\sum_{i=0}^k\sum_{a=1}^D|[y^a]P_i| .
```

因为 $`M^D\le N<(M+1)^D\le 2^DM^D`$，对 $`y\in[M]`$ 有 $`|P_i(y)|\le(C_0-16)N/2`$，从而 $`|n_i|\le X`$。一切未注明的隐常数可依赖固定的 $`\mathbf P`$。收缩指模长至多一的复函数，允许依赖 $`N`$。乘性只要求 $`f(1)=1`$ 和在互素数上的乘法公式。步权 $`w`$ 是 $`[M]`$ 上任意收缩，可以在看到所有其他函数之后选取。

令 $`I_0=[N]`$，$`I_i=[X]`$（$`i\ge1`$），将每个正整数上的函数限制在对应区间内，再延零到 $`\mathbb Z`$，记所得为 $`u_i`$。于是

```math
 A_w(v)=\frac1{NM}\sum_{y=1}^M w(y)\sum_{x\in\mathbb Z}\prod_i u_i(x+P_i(y)).
```

原始的 $`x`$ 截断永远在原零号槽里。任取槽 $`b`$，对每一行令 $`x'=x+P_b(y)`$，再令 $`Q_i=P_i-P_b`$，内和便是 $`\sum_{x'\in\mathbb Z}\prod_i u_i(x'+Q_i(y))`$。在 $`x'`$ 上重新限制 $`[N]`$ 会误删项。例如 $`P_b=y^2`$，$`D=2`$ 时，取 $`y>3M/4`$ 和 $`x>3N/4`$ 就会使 $`x'>N`$。在非负位移的全一输入下，这批点的损失与主项同阶。

记 $`\Pr,\mathbb E`$ 为原盒的均匀概率与期望，$`V=\{(x,y):\min_i n_i\ge1\}`$，$`\nu=\Pr(V)`$。每个 $`P_i`$ 无常数项。若 $`y\le\gamma M`$，则 $`|P_i(y)|\le\gamma C_0 N/2`$。取 $`\gamma=1/(2C_0)`$，再取 $`x>N/2`$ 即得 $`\nu\gg_{\mathbf P}1`$。写 $`\Pr_V,\mathbb E_V`$ 为条件化后的记号。非负位移时 $`\nu=1`$。对 $`P=-2y^2`$ 去掉无效点会改变主项，不能把 $`\Omega`$ 延到负数来替代条件化。原盒上带指示函数 $`1_V`$ 的结论只需把条件期望乘 $`\nu`$。

### 两种距离

取 $`Q_X=(\log(2X^2))^{1/125}`$，定义

```math
 m_T(f;X)=\min_{\substack{q\le Q_X,\ \chi\bmod q\\ |t|\le T}}\sum_{p\le X/2}
 \frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p},\qquad
 m_0=m_{\log X},\qquad m=m_{X^2}.
```

允许所有 Dirichlet 角色，包含诱导角色、模一角色，非单位处取零。下标 $`0`$ 是短时间搜索的简记。素数倒数和的 Mertens 公式 $`\sum_{p\le u}1/p=\log\log u+O(1)`$ 给

```math
 0\le m\le m_0\le 2L+O_{\mathbf P}(1),\qquad
 \log\log X=L+O_{\mathbf P}(1/\log N).
```

$`m,m_0`$ 本身已经是距离的平方，后面不会再开方。本文用的 Mertens 公式与 Chebyshev 界可见 Tenenbaum《Introduction to Analytic and Probabilistic Number Theory》第三版，第一部分。

### 两类多项式

称 $`j`$ 为**满尺度槽**，若对每个 $`i\ne j`$ 都有 $`\deg(P_i-P_j)=D`$。记 $`a_i=[y^D]P_i`$，包括可能为零的系数。条件等价于 $`a_j`$ 在整个列表中只出现一次，直接看最高项相减即可。全部槽满尺度时称为第一类。

若存在一个基 $`b`$，使 $`\{\deg(P_i-P_b):i\ne b\}`$ 有 $`k`$ 个不同正整数，称为第二类。因为至少有一个 $`D`$ 次差，换基后最高次仍是 $`D`$。两项情形同时属于两类。$`k\ge2`$ 时第二类恰有一个满尺度槽，因为在可用基下，除了最高次槽，所有槽的 $`D`$ 次系数都等于零。

在第二类内想让任意目标出现在非基槽，只需预先作一次选择。按某个可用基写成 $`0,Q_1,\ldots,Q_k`$，次数严格递增为 $`d_1,\ldots,d_k`$。若目标恰好是这个基，改以 $`Q_1`$ 作基，余项为 $`-Q_1,Q_2-Q_1,\ldots,Q_k-Q_1`$，次数依次仍为 $`d_1,d_2,\ldots,d_k`$。若改减 $`Q_j`$ 且 $`j\ge2`$，原基和前 $`j-1`$ 项都变成 $`d_j`$ 次。例如从 $`(0,y,y^2,y^3)`$ 减去 $`y^2`$，次数成为 $`2,2,3`$。可见“任意换基仍为不同次数”是错的。下文一律先选好与目标不同的基，再补缺失次数。

## 三、配套论文的确切输入与模型

参照[配套论文 02 的 LaTeX 原文](../02-quasipolynomial-us-multiplicative/paper/main.tex)定理 A、定理 C、引理 4.1、§5 和推论 2。下面把所用结论和全部参数写在这里，便于独立检算。配套论文是纸面预印本。引用它的地方继承了它的证明依赖，没有在此重证高阶逆定理。

定义 $`\Delta_X(g)=X^{-1}\max_{J\subset[X]\ {\rm AP}}|\sum_{n\in J}g(n)|`$，等差数列允许正公差和单点。取 $`Y=(\log X)^{10^{-6}},\ z_0=4Y`$。若 $`\Delta_X(f)\le1/Y`$，令 $`F=0`$。其余情形分三步。

1. 在 $`q_0\le2Y,\ \chi_0\bmod q_0,\ |t_0|\le Y^{10}`$ 上最小化

```math
\sum_{p\le X}\frac{1-\Re(f(p)\overline{\chi_0(p)}p^{-it_0})}{p}.
```

引理 4.1 的上限是 $`X`$，距离定义的上限是 $`X/2`$。两和相差 $`O(1)`$ 足以比较指数界，但不保证极小点相同。

2. 设 $`R(k)=1_{P^-(k)>z_0}`$，以 $`b(p)=R(p)f(p)\overline{\chi_0(p)}`$ 定义完全乘性函数 $`b`$。令 $`\sigma=1+1/\log X`$，在 $`|t|\le\log X`$ 上最大化 $`|\sum_{n\ge1}b(n)n^{-\sigma-it}|`$ 得 $`\tau`$。绝对一致收敛保证最大值存在，§5 给出 $`|\tau|\le2Y^{10}`$。
3. 唯一分解 $`n=dk`$，其中 $`d`$ 收下不超过 $`z_0`$ 的所有素数幂，余下部分为 $`k`$。约定 $`P^+(1)=1,P^-(1)=\infty`$。用原函数在粗数上的值作校准，令

```math
 B=\frac{\sum_{k\le X}R(k)f(k)\bar\chi_0(k) k^{-i\tau}}{\sum_{k\le X}R(k)},\qquad
 F(dk)=f(d)B\chi_0(k)k^{i\tau},\quad P^+(d)\le z_0<P^-(k).
```

分母至少含 $`1`$，因此 $`|B|\le1`$，$`F`$ 是收缩。标量 $`B`$ 可以偏离 $`1`$。这个构造先在共同的 $`[X]`$ 上完成，然后才截取 $`I_i`$。特别是零号槽绝不重新以 $`N`$ 校准。

对 $`g=f`$ 记 $`U=m_0`$，对 $`g=(f-F)/2`$ 记 $`U=\log\log X`$。定理 A、C 分别给出，在固定 $`s\ge2`$ 时

```math
 \|g\|_{U^s[X]}\ll_s \exp(-c_s U^{1/E_s}),\qquad
 \sup_{\beta\in\mathbb R,\,J\subset[X]\ {\rm AP}}
 \frac1X\left|\sum_{n\in J}g(n)e(\beta n)\right|\ll\exp(-c_g U).
```

第二式用定理中的固定圆周测试，维数与 Lipschitz 范数都是常数，$`c_g`$ 依次记为 $`c_A,c_C`$。分母始终是 $`X`$，因此单个稀疏剩余类不会免费获得正比于其长度的界。另有 $`\Delta_X(f-F)\ll Y^{-1}`$。指数 $`E_2=1`$，较高阶可按配套稿 §3 的记法取 $`E_s=A_s(1+b_s)`$，$`b_s=(s-1)(v+c+w_{\rm geom})`$，其中 $`A_s`$ 为逆定理的幂指数，$`v,c,w_{\rm geom}`$ 分别计入垂直分解、降阶、平移格的维数损失。本文只沿用这些有效的符号依赖。

对 $`I_0=[N]`$ 还要用推论 2。若 $`\|g\|_{U^s[N]}\ge\eta`$，置 $`u=\log(2/\eta)`$，则

```math
 U\ll_s u^{A_sb_s}(u^{A_s}+1+\log(X/N)).
```

二阶用改进式 $`U\ll u+1+\log(X/N)`$。这里 $`1+\log(X/N)=1+\log C_0`$ 有界，且 $`u\ge\log2`$。吸收常数后 $`U\ll_{s,\mathbf P}u^{E_s}`$，解出 $`\eta`$ 就得到同形范数界。这个补充防止把区间截断误认为范数的单调操作。

## 四、Type A 反例的三项核对

假定某对槽的差次数 $`d=\deg(P_i-P_j)<D`$。取 $`t=(\log X)^2`$，在 $`i,j`$ 两槽放 $`n^{it},n^{-it}`$，其余函数和步权取一。要否定两个全称命题，光看相位接近还不够，必须同时核算距离和实际模型。

### 第一步，短时间距离大，长时间距离为零

对任意角色 $`\psi\bmod q`$、实数 $`v`$ 和 $`\sigma=1+1/\log X`$ 有

```math
 \log|L(\sigma+iv,\psi)|=
 \Re\sum_{p\le X/2}\psi(p)p^{-1-iv}+O(1).
```

取 Euler 乘积对数的实部，二次及更高项绝对值总和至多 $`\sum_p1/(p(p-1))`$。在截断内把 $`p^{-\sigma}`$ 换成 $`p^{-1}`$，代价至多 $`(\log X)^{-1}\sum_{p\le X/2}(\log p)/p\ll1`$。尾和用 $`\pi(z)\ll z/\log z`$ 分部求和，归结为

```math
 \int_{X/2}^{\infty}\frac{du}{u^\sigma\log u}
 =\int_{\log(X/2)/\log X}^{\infty}\frac{e^{-v'}}{v'}\,dv'\ll1.
```

这里估计复数模的对数，不能直接用 $`L`$ 函数实部的上界。对 $`1\le\Re s\le2,\ |\Im s|=|v|\ge1`$，用周期平均 $`\mu_q=q^{-1}\sum_{a\le q}\psi(a)`$ 写 $`\psi(n)=\mu_q+r(n)`$，其中 $`\sum_{n\le u}r(n)=O(q)`$。截到 $`U=\lceil q(2+|v|)\rceil`$ 后，均值部分的尾为 $`\mu_q U^{1-s}/(s-1)+O((1+|v|)/U)`$，余项尾为 $`O(q(1+|v|)/U)`$。这在边线按解析延拓理解。前段逐项取绝对值得

```math
 |L(s,\psi)|\ll 1+\log(q(2+|v|)).
```

若 $`|u|\le\log X`$，则取 $`\psi=\overline\chi,\ v=u\mp t`$ 后 $`|v|\asymp(\log X)^2`$，$`q\le Q_X`$。故 $`|L|\ll1+L`$，取对数后至多 $`O(\log(2+L))`$。两槽都满足

```math
 m_0\ge L-O(\log(2+L)),\qquad m=0.
```

后式只需在长搜索中选模一角色和时间 $`\pm t`$。这解释了反例为何没有推翻后面的 F1b。

### 第二步，模型确实走零分支

若公差 $`a>2Y`$，数列长度 $`\le1+X/(2Y)<X/Y`$。若 $`a\le2Y`$，把相邻项间的积分除以 $`a`$ 作近似。每段误差至多该段上 $`n^{it}`$ 的总变差，首尾另付常数。由原函数 $`u^{1+it}/(1+it)`$ 得

```math
 \left|\sum_{n\in J}n^{it}\right|\le
 \frac{2X}{a\sqrt{1+t^2}}+O\left(1+\int_1^X\frac{t}{u}\,du\right)
 =o(X/Y).
```

共轭同样成立，故两个 $`F`$ 都等于零。换掉其中任何一个槽就足以使模型平均为零。

### 第三步，原平均保留整个有效域的质量

置 $`\kappa=(1-d/D)/2>0`$。在 $`V`$ 内排除 $`n_i`$ 或 $`n_j`$ 小于 $`N^{1-\kappa}`$ 的点。固定 $`y`$ 时，$`x`$ 的系数为一，故删去的比例 $`\ll N^{-\kappa}`$。余下点上

```math
 |t\log(n_i/n_j)|\le t\frac{|P_i(y)-P_j(y)|}{\min(n_i,n_j)}
 \ll_{\mathbf P}t N^{d/D-1+\kappa}=t\,O_{\mathbf P}(N^{-\kappa}).
```

由 $`|\exp(iu)-1|\le|u|`$ 得 $`A_1=\nu+O_{\mathbf P}((1+t)N^{-\kappa})`$。于是每个有短差的槽都拒绝任何仅随 $`m_0\to\infty`$ 而趋零的统一界。由第三节还知其固定阶全局 Gowers 范数趋零，故单靠这些范数的正幂同样无效。原模型的同时替换在含短差的族中失败，连 $`w=1`$ 都如此。$`(0,y^2,y^2+y)`$ 中两个非零多项式线性无关，作差却只有一次。线性无关性不能补救这一步。

### 步权还能制造另一个陷阱

取两槽，$`v_0(n)=e(-\alpha n),v_1(n)=e(\alpha n)`$，$`w(y)=e(-\alpha P(y))`$，其中 $`\alpha`$ 固定无理。积在 $`V`$ 上为一，平均为 $`\nu`$，若 $`P(y)\ge0`$ 则等于一。对固定的公差界 $`q\le C`$，几何级数给

```math
 \sup_{a,J}\left|\sum_{l\in J}e(\alpha(a+ql))\right|
 \ll \|\alpha q\|_{\mathbb T}^{-1}=O_{\alpha,C}(1)
```

（$`J`$ 为整数区间）。若再乘一个在模 $`q`$ 类上总变差有界的慢变函数，分部求和后仍然有界。用 $`X`$ 归一后趋零。因此任意步权下，针对任意收缩的逆命题不能只输出慢变相关。这一例用的是加法相位，只反驳相应的逆命题。保留一个全局线性频率正好能避开它。

## 五、任意族的满尺度槽，F1a 与 F2a

**F1a。** 若 $`j`$ 满足满尺度条件，$`v_j=f`$ 乘性，则对任意其余收缩、任意步权，

```math
 |A_w(v)|\ll_{\mathbf P} e^{-c_{\mathbf P}m_0(f;X)^{1/E_s}}.
```

**F2a。** 任意多个满足该条件的槽可同时由 $`f_i`$ 换成上述 $`F_i`$，误差 $`\ll_{\mathbf P}e^{-c_{\mathbf P}L^{1/E_s}}`$。其他槽无需乘性。可取有限多个调用中最大的 $`E_s`$。结合第四节，这也给出全局模型的全槽替换对所有乘性输入成立的充要条件，即全部 $`D`$ 次系数两两不同。

### 5.1 把整数定理写成相同的单位

直接用 [Matthiesen–Teräväinen–Wang，命题 3.1，式 (3.1)](https://arxiv.org/pdf/2405.12190#page=6)（MTW）。按其符号将 $`N`$ 改写为 $`M`$，把目标排在末尾，$`1\le\deg Q_1\le\cdots\le\deg Q_k=D`$，对 $`1\le i<k`$ 有 $`\deg(Q_k-Q_i)=D`$，首项系数 $`c_i`$，系数绝对值 $`\le C|c_k|`$，同次 $`|c_i|\ge|c_k|/C`$，$`|c_k|\le M^\eta`$，$`\eta`$ 依赖 $`D`$ 充分小。$`u_i`$ 支撑于 $`J=[-CM^D,CM^D]\cap\mathbb Z`$，$`Q_0=0`$。对所有收缩（含 $`\theta`$）有

```math
 \left|M^{-D-1}\sum_{x\in\mathbb Z,y\in[M]}\theta(y)\prod_i u_i(x+Q_i(y))\right|
 \ll_{C,D,k}|c_k|^{K_0}\left(M^{-1}+\|u_k\|_{U^s[J]}\right)^{1/K_0},
 \qquad s,K_0\ll_{D,k}1.
```

以任意不同于目标的槽为基重排，$`Q_k`$ 对应目标。满尺度条件给 $`\deg Q_k=D`$ 和每个所需的差次数。首项系数是固定非零整数，取 $`C\ge2`$ 足够大即可处理系数比和支撑，因为 $`X\le C_0 2^D M^D`$。$`|c_k|\le M^\eta`$ 对充分大的 $`N`$ 成立。定理左端等于 $`(N/M^D)|A_w|`$，转回原式乘 $`M^D/N\le1`$。命题已含任意步权，不能把无权版本直接套到加权和上。其证明中消去权的关键是对 $`y`$ 用 Cauchy–Schwarz，把内和模平方写成对 $`x`$ 与 $`x+a`$ 的双和，再对位移 $`a`$ 平均。

### 5.2 零延拓与循环群到底相差什么

对长度为 $`H`$ 的整数区间 $`I`$，记 $`\mathcal Q_s(I)`$ 为所有 $`n,h_1,\ldots,h_s\in\mathbb Z`$ 使 $`n+\epsilon\cdot h\in I`$ 对每个 $`\epsilon\in\{0,1\}^s`$ 成立的元组。记 $`C_s(I)=|\mathcal Q_s(I)|`$。包含零步长和负步长，令 $`\mathcal C`$ 表示复共轭。范数约定为

```math
 \|u\|_{U^s[I]}^{2^s}
 =\frac{1}{C_s(I)}
 \sum_{\mathcal Q_s(I)}\prod_\epsilon
       \mathcal C^{|\epsilon|}u(n+\epsilon\cdot h).
```

取 $`n`$ 在前半段、各 $`h_i`$ 在 $`[0,H/(2s)]`$ 给下界。只规定起点和 $`s`$ 个相邻顶点给上界。故 $`C_s(I)\asymp_s H^{s+1}`$。若 $`I\subset J`$ 且 $`u`$ 在 $`J\setminus I`$ 延零，则两边的非零立方体完全相同，得到严格恒等式

```math
 \|u\|_{U^s[J]}^{2^s}
 =\frac{C_s(I)}{C_s(J)}\|u\|_{U^s[I]}^{2^s}.
```

选整数 $`R`$ 使 $`2^{s+2}|J|<R\le2^{s+3}|J|`$，平移 $`J`$ 后嵌入 $`G=\mathbb Z/R\mathbb Z`$，记延拓为 $`\widetilde u`$。群中一个有贡献的立方体每个顶点在 $`J`$ 内有唯一代表。平行的两条边之差模 $`R`$ 为零，作为整数其绝对值小于 $`2|J|`$，只能等于零。因此所有平行边有相同整数步长，逐顶点还原后得到唯一整数立方体。于是

```math
 \|\widetilde u\|_{U^s(G)}^{2^s}
 =R^{-(s+1)} C_s(I)\|u\|_{U^s[I]}^{2^s}.
```

若外部定理给出的阶只有一，先在群上用 Gowers–Cauchy–Schwarz 所得的 $`\|\widetilde u\|_{U^1(G)}\le\|\widetilde u\|_{U^2(G)}`$（见 Tao–Vu《Additive Combinatorics》），再按上式还原。$`|I|,|J|,R`$ 在固定参数下同阶，损失是常数。此处比较的是同一延零函数，截掉原函数的非零部分要另用第三节的移动等差数列推论。

### 5.3 收尾

对目标用第三节，代入得到 $`M^{-1/K_0}+\exp(-c_s U^{1/E_s}/K_0)`$ 的常数倍。因为 $`U\le2L+O(1)`$，前项可吸收。多槽替换按任意固定顺序使用

```math
 \prod_{i=1}^l f_i-\prod_{i=1}^l F_i
 =\sum_{j=1}^l\left(\prod_{i<j}F_i\right)(f_j-F_j)
                   \left(\prod_{i>j}f_i\right).
```

每项以 $`(f_j-F_j)/2`$ 为目标，其他因子模长不超过一，总损失至多 $`2h`$。结合第四节，逐槽的满尺度条件对 $`m_0`$ 消去和原模型替换都是充要的。例 $`(0,y^2,2y^2)`$ 的三个最高系数分别为 $`0,1,2`$，所以全槽都能用。即使有 $`n_0-2n_1+n_2=0`$ 这一关系也不妨碍此证明。正因为存在该关系，取三个系数为 $`\alpha,-2\alpha,\alpha`$ 的线性相位会使乘积为一，不能用简单均值代替高阶范数。

## 六、可换基为不同次数时，F1b 与 F2b

**F1b。** 若在某一槽作基后其余多项式次数两两不同，则每个乘性槽均有

```math
 |A_w(v)|\ll_{\mathbf P}\exp(-c_*m(f;X)).
```

对满尺度槽可改成 $`\exp(-c_*'m_0)`$，且 **F2b** 在这些槽的替换误差为 $`\ll_{\mathbf P}\exp(-c_*''L)`$。包含任意非常数 $`P`$ 所成的两槽构型 $`(0,P)`$。结论中 $`w`$ 可依赖 $`N`$ 和所有函数。由对偶还可把 $`y`$ 平均放到 $`x`$ 和的绝对值外。

### 6.1 从任意步权提取一个多项式相位

先按第二节选与目标不同的可用基，记新族为 $`0,Q_1,\ldots,Q_k`$，正次数递增，所有函数支撑于 $`[X]`$。设 $`H(y)=N^{-1}\sum_x\prod_i u_i(x+Q_i(y))`$。由于保留了原零号槽的截断，$`|H|\le1`$。若 $`|A_w|\ge\delta`$，$`0<\delta<1/2`$，则 $`\mathbb E_y|H|^2\ge\delta^2`$。[Teräväinen 定理 4.1 和 (3.3)](https://arxiv.org/pdf/2401.03174#page=9) 在 $`[-CM^D,CM^D]`$ 上对任意收缩 $`\theta`$ 给出

```math
 \left|M^{-D-1}\sum_{x\in\mathbb Z,y\in[M]}\theta(y)\prod_i u_i(x+Q_i(y))\right|
 \ll_{\mathbf Q,C}\left(M^{-1}+\sup_{\deg R\le D,\ R\in\mathbb R[y]}
 |\mathbb E_y\theta(y)e(-R(y))|\right)^{1/K},\quad 1\le K\ll_D1.
```

直接把 $`w`$ 代入只会告诉我们 $`w`$ 与某个多项式相位相关，不能保证换成该相位之后原平均还大。应该令 $`\theta=\overline H`$，此时左边为 $`(N/M^D)\mathbb E_y|H|^2\ge\delta^2`$。两边取 $`K`$ 次幂，若 $`M^{-1}`$ 已占下界的一半以上，便有 $`M\ll\delta^{-2K}`$。否则对右边的和取共轭可得某个 $`\deg R\le D`$ 满足

```math
 |\mathbb E_y H(y)e(R(y))|\gg_{\mathbf P}\delta^{2K}.
```

若只有 $`Q_1=y^2`$，抽出的 $`R`$ 可能还带一次项，这个缺口不能靠乘 $`e(\beta n)`$ 在原两槽之间消去。对每个缺失的次数 $`a`$ 添上多项式 $`y^a`$，函数取 $`1_{[Z]}`$，其中 $`Z=X+N`$。基槽支撑保证在原乘积非零处 $`1\le x'\le X`$，故 $`1\le x'+y^a\le Z`$。添槽完全不改变平均。按次数重排后记多项式为 $`\widetilde Q_1,\ldots,\widetilde Q_D`$。逐次从最高次系数除以对应的非零首项系数并相减，得到

```math
 R(y)=R(0)+\sum_{i=1}^D\beta_i\widetilde Q_i(y),\qquad
 \prod_{i=1}^D e(\beta_i(x'+\widetilde Q_i(y)))\cdot
 e\left(-x'\sum_{i=1}^D\beta_i\right)=e(R(y)-R(0)).
```

将左边每一因子并入相应槽函数，便得到无权平均。常数相位不影响模长。所有频率对整个盒固定。选基发生在补次数之前，故满尺度目标的次数 $`\ell_j`$ 必为 $`D`$。例如原两槽 $`(0,y^2)`$ 中若要控制零号槽，应先减 $`y^2`$ 再补 $`y`$。若先补 $`y`$ 再改减 $`y`$，原零号槽成了一次槽，会丢掉下一步所需的二次尺度。

### 6.2 逆定理输出的每一个量

[Shao–Wang，定理 1.3、定义 2.1](https://arxiv.org/pdf/2505.16822#page=3) 的整数版本为，系数有界、次数互异，$`M\asymp_C Z^{1/D}`$，收缩支撑在 $`[Z]`$，若以 $`ZM`$ 归一的无权平均模至少 $`\rho\in(0,1/2)`$，则 $`M\ll_{C,D}\rho^{-B}`$，或存在正整数 $`q\ll_{C,D}\rho^{-B}`$，每个非基槽均有收缩 $`\phi_i`$ 满足

```math
 |\phi_i(n+qa)-\phi_i(n)|\ll_{C,D}\rho^{-B}M^{-\deg Q_i}|a|,
 \qquad \left|\sum_n u_i(n)\phi_i(n)\right|\gg_{C,D} Z\rho^B.
```

这里 $`B\ge1`$ 取能同时覆盖原定理全部 $`O_D(1)`$ 的统一指数，和第三节的模型标量分开使用。取 $`Z=X+N`$，$`\rho=c_{\mathbf P}\delta^{2K}`$，令 $`R_*=2KB`$。小尺度分支给 $`\delta\ll M^{-1/R_*}`$。另一分支在目标槽给出下式，其中 $`I=I_j`$ 是原目标支撑

```math
 q\ll\delta^{-R_*},\quad {\rm Lip}_{q\mathbb Z}\phi\ll\delta^{-R_*}M^{-\ell_j},\quad
 X^{-1}\left|\sum_{n\in I}v_j(n)e(\beta n)\phi(n)\right|\gg\delta^{R_*}. \tag{1}
```

不加权时可以直接从第二步开始，无需补次数，$`\beta=0`$。这也涵盖一般 $`w=1`$ 时后文的局部替换。

为检查归一化，注意 $`Z/M^D`$ 介于 $`C_0+1`$ 和 $`2^D(C_0+1)`$ 之间，所有系数有固定界。所得无权平均从 $`NM`$ 改用 $`ZM`$ 作分母只损失 $`1/(C_0+1)`$，选 $`c_{\mathbf P}`$ 充分小即使 $`\rho<1/2`$ 且仍达到阈值。式 (1) 中的 $`v_j`$ 已经剥离附加相位，恢复为原输入。$`\phi`$ 的慢变性以步数 $`|a|`$ 计量，在不同剩余类间不要求连续。小尺度分支给出的 $`M^{-1/R_*}`$ 比本文所需任意固定负对数幂都小。以下若平均非零可取 $`\delta=|A_w|/3`$，因此对 $`\delta`$ 的上界直接给出平均的上界。

### 6.3 如何保住固定频率

[Matomäki–Radziwiłł–Tao，v3 定理 1.7](https://arxiv.org/pdf/1503.05121v3#page=6) 在 $`10\le H_0\le X`$ 给

```math
 \sup_{\alpha\in\mathbb T}\frac1{H_0 X}\int_0^X
 \left|\sum_{u<n\le u+H_0} f(n)e(\alpha n)\right|du
 \ll e^{-\mathcal M/20}+\frac{\log\log H_0}{\log H_0}+(\log X)^{-1/700}.
```

$`\mathcal M`$ 的素数取到 $`X`$，角色模数取到 $`\min((\log X)^{1/125},(\log H_0)^5)`$，时间绝对值至多 $`X`$。与 $`m`$ 比，每个候选的和增加非负项，候选范围缩小，故 $`\mathcal M\ge m`$。取

```math
 H_0=\lfloor M^{1/2}\rfloor,\qquad \log H_0\sim (\log X)/(2D).
```

因为 $`m\le2\log\log X+O(1)`$，有 $`(\log X)^{-1/700}\ll e^{-m/2000}`$，另两项也被此界控制。把 $`I=[J]`$ 上的和从固定区间写成滑窗积分，对 $`|g|\le1`$ 有

```math
 \frac1X\sum_{n\le J}g(n)=
 \frac1{XH_0}\int_0^{J-H_0}\sum_{u<n\le u+H_0}g(n)\,du
 +O(H_0/X).
```

离两端至少 $`H_0`$ 的数出现的积分长度恰为 $`H_0`$，其余至多 $`2H_0`$ 个数只收部分权重。对 $`g(n)=f(n)e(\beta n)\phi(n)`$，在每窗每个模 $`q`$ 类中任选代表点，令 $`c_u(a)`$ 为其 $`\phi`$ 值，空类补零。由 (1)，每项的冻结误差至多常数乘 $`\delta^{-R_*} H_0/M^{\ell_j}`$。冻结值可写作

```math
 c_u(n\bmod q)=\sum_{b=0}^{q-1}\widehat c_u(b)e(bn/q),
 \qquad \widehat c_u(b)=q^{-1}\sum_{a\bmod q} c_u(a)e(-ab/q).
```

由于 $`|\widehat c_u(b)|\le1`$，三角不等式后可对每个固定频率 $`\beta+b/q`$ 单独应用上述积分估计，把非负积分域放宽到 $`[0,X]`$。总损失 $`q\ll\delta^{-R_*}`$。这里允许系数随窗而变，却没有把频率上确界移进积分。合并得

```math
 \delta^{R_*}\ll H_0/X+\delta^{-R_*}(H_0/M^{\ell_j}+e^{-m/2000}).
```

乘 $`\delta^{R_*}`$。由 $`\ell_j\ge1`$，有 $`H_0/M^{\ell_j}\le M^{-1/2}`$。再用 $`m\le2L+O(1)`$ 吸收两项幂小误差，得 $`\delta^{2R_*}\ll e^{-m/2000}`$。故 $`c_*=1/(4000R_*)`$ 可取。整个论证至此没有使用配套稿的高阶估计。

### 6.4 满尺度目标为什么能缩短搜索

$`\ell_j=D`$ 时直接沿模 $`q`$ 类分部求和。对某类中的递增点 $`n_1,\ldots,n_l`$，令 $`S_a=\sum_{i\le a}v_j(n_i)e(\beta n_i)`$，则

```math
 \sum_{i=1}^l v_j(n_i)e(\beta n_i)\phi(n_i)
 = S_l\phi(n_l)+\sum_{a<l} S_a(\phi(n_a)-\phi(n_{a+1})).
```

每个 $`S_a`$ 都是第三节允许的等差数列相位和。每类的变差至多 $`O(\delta^{-R_*}X/M^D)=O_{\mathbf P}(\delta^{-R_*})`$。对所有类相加，$`q`$ 再损失一次 $`\delta^{-R_*}`$。与 (1) 比较便有

```math
 \delta^{R_*}\ll \delta^{-2R_*}e^{-c_g U}.
```

对 $`v_j=f`$ 得 $`c_*'=c_A/(3R_*)`$，对 $`v_j=(f-F)/2`$ 得 $`c_*''=c_C/(3R_*)`$。替换用第五节的乘积恒等式。若 $`\ell_j<D`$，上式之前的变差出现 $`X/M^{\ell_j}\asymp M^{D-\ell_j}`$，无法吸收，第四节说明这正对应真实反例。

## 七、无权时怎样保存慢槽的信息

只考虑第二类和 $`w=1`$。满尺度槽仍可用 $`F`$。其余槽把 $`I_j`$ 从左到右切成连续长度 $`H_0`$ 的块，尾块不足也保留，设

```math
 W=\operatorname{lcm}\big(1,\ldots,\lfloor(\log X)^{1/4}\rfloor\big).
```

由 $`\log W\le(\log X)^{1/4}\log\log X`$ 知 $`W=X^{o(1)}`$。把各块与模 $`W`$ 剩余类求交，若 $`n`$ 所在的非空格为 $`C(n)`$，令

```math
 G_j(n)=\frac{1}{|C(n)|}\sum_{m\in C(n)}u_j(m)\qquad(n\in I_j),
```

区间外取零。每格中 $`g_j=(u_j-G_j)/2`$ 的和为零。若这个差槽的无权平均达到 $`\delta_0=(\log X)^{-1/(8B)}`$，直接用第六节的无权逆定理，必要时按第二节改基。小尺度分支 $`M\ll(\log X)^{1/8}`$ 不可能。所得 $`q\ll(\log X)^{1/8}`$，对充分大的 $`X`$ 有 $`q\mid W`$。在每格选 $`n_C`$，则

```math
 X^{-1}\left|\sum_n g_j(n)\phi(n)\right|
 =X^{-1}\left|\sum_C\sum_{n\in C}g_j(n)(\phi(n)-\phi(n_C))\right|
 \ll(\log X)^{1/8}M^{-1/2}.
```

逆定理下界为 $`\gg(\log X)^{-1/8}`$，矛盾。故每个这样的差槽都只贡献 $`O(\delta_0)`$。所有槽同时作上述选择，误差为 $`O_{\mathbf P}((\log X)^{-1/(8B)}+e^{-c_*''L})`$。慢槽的格平均甚至不需要乘性。若带任意步权，式 (1) 中多出 $`e(\beta n)`$，格内和为零无法消去这一因子，本文没有在这种情形证明相同替换。

## 八、F3 的精确表述与有效相位引理

在第一类或第二类中，每槽单独选择 $`A_i=\Omega`$ 或 $`\omega`$，前者计重数，后者只计不同素因子，都令 $`A_i(1)=0`$。第二类取 $`E=1`$，仅属于第一类时取第五节各目标所用 $`E_s`$ 的最大值。固定整数 $`b\ge2`$ 和任意余数向量，所求为

```math
 \Pr_V(A_i(n_i)\equiv r_i\bmod b\ \forall i)
 =b^{-h}+O_{\mathbf P,b}(e^{-c_{\mathbf P,b}L^{1/E}}).
```

特别地 $`\lambda=(-1)^\Omega`$ 的全部 $`2^h`$ 个符号向量各有概率 $`2^{-h}+O_{\mathbf P}(e^{-c_{\mathbf P}L^{1/E}})`$。对全部 $`\mathbf a\in\mathbb Z^h`$ 一致有

```math
 L^{h/2}\Pr_V(A_i(n_i)=a_i\ \forall i)=
 (2\pi)^{-h/2}\exp\!\left(-\sum_i\frac{(a_i-L)^2}{2L}\right)
 +O_{\mathbf P}(L^{-1/3}).
```

这里 $`\Pr_V`$ 在各位移非负时就是全盒概率。点概率误差是乘上 $`L^{h/2}`$ 以后的绝对误差，没有远尾的相对断言。第二类的证明只需第六节到 6.3 为止的公开输入及下面的解析估计。第一类若不能化成第二类，证明依赖配套稿定理 A 和推论 2。

对素数上恒取 $`e(\alpha)`$ 的乘性收缩 $`v`$，$`|\alpha|\le1/2`$，有

```math
 m_0(v;X)\ge m(v;X)\ge 10^{-4}\alpha^2 L-O(1). \tag{2}
```

配套稿引理 7.1 处理短搜索，下面从头验证时间延长后的版本，以免在第二类中偷换参数。

### 8.1 短时间 $`|u|\le\log X`$

令 $`V_0=\exp(\sqrt{\log X})`$。用 Davenport《Multiplicative Number Theory》第三版第 14、20 章带可能实零项的角色素数定理。对 $`v_0\ge V_0`$，有 $`\log q\ll\log\log v_0=o(\sqrt{\log v_0})`$，故 $`\sum_{p\le v_0}\overline\chi(p)\log p`$ 的主项是主角色时的 $`v_0`$，另有可能的 $`-v_0^\beta/\beta`$ 和 $`O(v_0e^{-c\sqrt{\log v_0}})`$ 误差。这里从素数幂改回素数损失 $`O(\sqrt{v_0}\log^2 v_0)`$，诱导角色漏掉的素数权重至多 $`\log q`$。

若实本原非主角色 $`\chi^*`$ 的导子为 $`r_0`$，二次域类数公式给 $`L(1,\chi^*)\gg r_0^{-1/2}`$，实二次域调节子有绝对正下界，虚二次域单位数至多六。对 $`1-1/\log(2r_0)\le\sigma'\le1`$，把导数级数截到 $`r_0`$，前段 $`\ll\sum_{n\le r_0}(\log n)/n\ll\log^2(2r_0)`$，后段用周期部分和 $`\le r_0`$ 分部求和，得 $`O(r_0^{1-\sigma'}\log(2r_0))`$。故由中值定理，或零点更远时直接有

```math
 1-\beta\gg\frac{1}{\sqrt{r_0}\log^2(2r_0)},\qquad
 (1-\beta)\sqrt{\log v_0}\gg
 \frac{(\log X)^{1/4-1/250}}{(1+L)^2}.
```

右边趋无穷，例外零项可有效并入误差。对权 $`v_0^{-1-iu}/\log v_0`$ 分部求和，误差至多 $`O((1+|u|)(1+\log X)^2 e^{-c\sqrt{\log V_0}})=O(1)`$。非主角色没有主项，主角色留下

```math
 \int_{\log V_0}^{\log(X/2)}e^{-iuz}\frac{dz}z,
```

当 $`|u|\ge1/\log V_0`$ 时分部积分给 $`O(1/(|u|\log V_0))=O(1)`$。这些情形都在这条素数带上产生 $`L/2-O(1)`$ 的距离平方。最后，若是主角色且 $`|u|<1/\log V_0`$，改取

```math
 \exp((\log X)^{1/8})<p\le\exp((\log X)^{1/4}).
```

每个素数都大于 $`q`$，而 $`|u|\log p\le(\log X)^{-1/4}`$。此带倒素数和为 $`L/8+O(1)`$，以倒素数加权的转角总扰动为 $`o(1)`$。由 $`1-\cos(2\pi\alpha)\ge8\alpha^2`$ 得 $`\alpha^2L-O(1)`$，带外各项非负。

### 8.2 长时间 $`\log X<|u|\le X^2`$

只估扭曲素数和的实部无法控制它再乘上 $`e(\alpha)`$ 后的实部。先把 $`\alpha`$ 的影响压小。将 $`0,\alpha,\ldots,32\alpha`$ 的小数部分放入 $`32`$ 个等长区间，取落入同一区间的两个点之差。如此有 $`1\le a\le32`$ 且 $`\|a\alpha\|_{\mathbb T}\le1/32`$。写 $`z_p=\chi(p)p^{iu}`$，$`S=\sum_{p\le X/2}1/p=L+O(1)`$，$`\mathcal D`$ 为当前候选的距离平方。若 $`|z_p|=1`$，则

```math
 |1-z_p^a|\le |1-e(a\alpha)|+a|e(\alpha)-z_p|.
```

平方再除以二，用 $`|1-z|^2=2(1-\Re z)`$。若 $`z_p=0`$，直接比 $`1`$ 和 $`2a^2`$。求和得到

```math
 \sum_{p\le X/2}(1-\Re z_p^a)/p
 \le 2a^2\mathcal D+2(1-\cos(2\pi a\alpha))S.
```

由 [Khale 式 (2.4) 中所引 Ford 定理 1](https://arxiv.org/pdf/2210.06457#page=3)，对 $`|v|\ge3`$ 和 $`0<b/q\le1`$，

```math
 |\zeta(1+iv,b/q)-(b/q)^{-1-iv}|\ll(\log |v|)^{2/3}.
```

对 $`\psi=\chi^a`$ 使用 $`L(s,\psi)=q^{-s}\sum_{b=1}^q\psi(b)\zeta(s,b/q)`$，首项的模长之和至多 $`\sum_{b\le q}1/b`$。因此实部一上有 $`\log(2q)+(\log|v|)^{2/3}`$ 的常数倍上界。要移动到 $`\sigma=1+1/\log X`$，对 $`|v'|\ge6`$ 在矩形 $`1\le\Re s\le2,\ |\Im s-v'|\le|v'|/2`$ 上考察

```math
 L(s,\psi)\exp((s-1-iv')^2).
```

左边高度绝对值至少三，右边以 $`e\zeta(2)`$ 控制，上下两边用第四节周期截断界乘 $`\exp(1-|v'|^2/4)`$。矩形避开可能的极点。最大模原理便给出同阶上界。取 $`v'=-au`$，有 $`\log |v'|\le 2\log X+\log32`$。由第四节的 Euler 截断，

```math
 \Re\sum_{p\le X/2}z_p^a/p
 =\log|L(\sigma-iau,\chi^a)|+O(1)\le (2/3)L+O(1).
```

故前述左端至少 $`L/3-O(1)`$。另一端用 $`2(1-\cos(2\pi/32))<0.04`$ 后得到

```math
 \mathcal D\ge \frac{1/3-0.04}{2048}L-O(1).
```

系数大于 $`10^{-4}`$。结合短时间估计并在一切角色与时间中取最小值，即证 (2)。

## 九、离散 Fourier 反演与有效域的周期测试

### 9.1 余数向量和全部符号

由互素加法性，$`e(\alpha A_j(n))`$ 普通乘性，素数处取 $`e(\alpha)`$。展开

```math
 1_{A_j(n)\equiv r_j\bmod b}
 =\frac1b\sum_{l=0}^{b-1}e(-lr_j/b)e(lA_j(n)/b).
```

乘开后，全零项在 $`\mathbb E_V`$ 下贡献 $`b^{-h}`$。每个非零频率向量至少有一个槽满足 $`\|l_j/b\|_{\mathbb T}\ge1/b`$。选它为目标，用 (2) 和 F1a 或 F1b，再除 $`\nu\gg1`$，即得第八节的模类公式。带任意步权时确切为

```math
 \mathbb E_V[w(y)1_{\mathbf A\equiv\mathbf r\bmod b}]
 = b^{-h}\mathbb E_V[w(y)]+O_{\mathbf P,b}(e^{-c_{\mathbf P,b}L^{1/E}}).
```

若 $`V`$ 是全盒，主项中的步权均值就是 $`M^{-1}\sum_y w(y)`$。若 $`P_i`$ 可取负值，就要按每行的有效长度加权。取 $`w=1,b=2`$，全选 $`\Omega`$，即得 $`2^h`$ 种 Liouville 符号的各自概率。只证明所有槽的乘积平均小，无法代替对每个非空子集的控制。

### 9.2 在不规则边界上使用中国剩余定理

接下来先证任意双变量模 $`q`$ 周期收缩 $`g`$ 都满足

```math
 \mathbb E_V g(x,y)
 =q^{-2}\sum_{a,b\bmod q}g(a,b)+O_{\mathbf P}(q/M).
```

令 $`c_y=\min(N,\max_i(-P_i(y)))`$，其中 $`P_0=0`$，有效行长 $`\ell_y=N-c_y`$。固定 $`y`$ 后将 $`x`$ 方向拆成整周期和尾段，行和与 $`\ell_y g_1(y)`$ 相差至多 $`2q`$，$`g_1(y)=q^{-1}\sum_{a\bmod q}g(a,y)`$。减去 $`g_1`$ 的周期均值后，部分和模长至多 $`2q`$。又由最大值、截断的 Lipschitz 性，

```math
 \sum_{y<M}|\ell_{y+1}-\ell_y|
 \le \sum_i\sum_{y<M}|P_i(y+1)-P_i(y)|\ll_{\mathbf P}M^D\le O_{\mathbf P}(N).
```

按 $`y`$ 分部求和，第二步总损失 $`O_{\mathbf P}(qN)`$。合并第一步的 $`O(qM)`$，除以 $`\nu NM`$ 即得断言。另外每个正整数作为 $`n_j`$ 的原像数至多 $`M`$，因而对任意整数 $`d\ge1`$，

```math
 \Pr_V(d\mid n_j)\le\frac{M\lfloor X/d\rfloor}{\nu NM}\ll_{\mathbf P}1/d.
```

这条对接近 $`X`$ 的除数仍然有效。逐行估计若每次都留 $`1/N`$ 的尾项，在对很多素数求和时就不如这一界方便。

### 9.3 附算一个平方自由模式

对 $`\epsilon_i\in\{1,-1\}`$，$`\mu`$ 为 Möbius 函数，利用 $`1_{\mu(n_i)=\epsilon_i}=(\mu(n_i)^2+\epsilon_i\mu(n_i))/2`$。含 $`\mu`$ 一次幂的任一项都可用该槽作目标，因为在素数上 $`\mu(p)=-1`$。余下平方自由主项对 $`w=1`$ 给出

```math
 \Pr_V(\mu(n_i)=\epsilon_i\ \forall i)=
 2^{-h}\prod_p \frac{\#\{(x,y)\bmod p^2:\ p^2\nmid x+P_i(y)\ \forall i\}}{p^4}
 +O_{\mathbf P}(e^{-cL^{1/E}}).
```

每因子 $`\ge1-h/p^2`$ 且正（取 $`y=0,x=1`$）。取 $`U=(\log N)^{1/2}`$，模 $`\prod_{p\le U}p^2\le e^{O(U)}`$ 的 CRT 误差 $`\ll e^{O(U)}/M`$，大素数尾 $`\ll_{\mathbf P}\sum_{p>U}p^{-2}\ll 1/U`$，这里使用了上一小节的两条估计。平方对的因子是 $`1-2/p^2+1/p^3`$，交集要求 $`p\mid y`$。同一论证给指定平方自由槽及其余槽模 $`b`$ 的联合模式，局部因子只筛指定槽。

## 十、F3 的连续反演，先分离两种频率

记 $`\mathbf A=(A_j(n_j))_{0\le j\le k}`$，$`\Phi(t)=\mathbb E_V\exp(i\sum_j t_j(A_j(n_j)-L)/\sqrt L)`$，$`u_j=(a_j-L)/\sqrt L`$。对每个整数差 $`m'`$ 使用 $`(2\pi)^{-1}\int_{-\pi}^{\pi}\exp(i\theta m')\,d\theta=1_{m'=0}`$。在每一坐标换元 $`t_j=\theta_j\sqrt L`$，Jacobian 正好解释左端的缩放因子，得到

```math
 L^{h/2}\Pr_V(\mathbf A=\mathbf a)
 =(2\pi)^{-h}\int_{[-\pi\sqrt L,\pi\sqrt L]^h}\Phi(t)e^{-it\cdot u}\,dt .
```

注意这里指数用弧度制，送入 (2) 的相位应为 $`\alpha_j=t_j/(2\pi\sqrt L)`$。积分盒中 $`|\alpha_j|\le1/2`$。选 $`|t_j|=\|t\|_\infty`$，中心化只产生模长为一的标量。若 $`\|t\|_\infty`$ 大于一个足够大的固定常数，则 (2) 给 $`m\gg\|t\|_\infty^2`$。在余下有界区域直接用 $`|\Phi|\le1`$。两种情形合并，F1a 或 F1b 给出

```math
 |\Phi(t)|\ll_{\mathbf P}\exp(-c_{\mathbf P}\|t\|_\infty^{2/E}).
```

这里条件概率只付出 $`1/\nu`$，因零延拓自动插入 $`1_V`$。如果只知道最高槽的界，在该槽频率为零、另一个坐标很大时就会失去这一步。

设 $`T=(\log L)^{2E+2}`$。在 $`\|t\|_\infty>T`$ 的积分域上，以全盒体积乘最坏值，误差

```math
 \ll_{\mathbf P} L^{h/2}\exp(-c_{\mathbf P}(\log L)^{4+4/E})
 \ll_{\mathbf P}L^{-10h}.
```

高斯函数在整个 $`\mathbb R^h\setminus[-T,T]^h`$ 上的积分也满足这个界，可由一维尾积分和并集估计看出。余下只需在内盒将特征函数换成高斯特征函数，误差再乘体积 $`(2T)^h`$。此处内盒宽度随 $`L`$ 增大，固定 $`t`$ 的弱收敛并不足用。

## 十一、内盒的小素数截断与 CRT 矩比较

### 11.1 删去的素因子平均有多少

**删因子与重心。** 内盒令 $`r=\lfloor L^{1/8}\rfloor,\ z=N^{1/(10Dr)}`$，

```math
 Z_p=L^{-1/2}\sum_j t_j(1_{p\mid n_j}-1/p),\qquad S_z=\sum_{p\le z} Z_p .
```

按定义 $`\omega(n)=\sum_{p\mid n}1`$，$`\Omega(n)=\sum_{p^a\mid n,\,a\ge1}1`$。第九节的单槽原像界给出

```math
 \mathbb E_V(\Omega(n_j)-\omega(n_j))
 \ll_{\mathbf P}\sum_p\sum_{a\ge2}p^{-a}
 =\sum_p\frac1{p(p-1)}<\infty.
```

大素数的一次幂平均贡献 $`\ll_{\mathbf P}\sum_{z<p\le X}1/p=\log(10Dr)+O_{\mathbf P}(1)`$。同时要改中心，因为 $`\log\log z=L-\log(10Dr)`$，所以 $`|L-\sum_{p\le z}1/p|\ll_{\mathbf P}\log L`$。逐坐标乘 $`|t_j|/\sqrt L`$ 后求和，最后用 $`|e^{ia}-e^{ib}|\le|a-b|`$，得到

```math
 |\Phi(t)-\mathbb E_V e^{iS_z}|\ll_{\mathbf P}T\log L/\sqrt L. \tag{3}
```

### 11.2 独立的是素数，不能把同一素数下的各槽也拆开

对每个 $`p\le z`$ 独立抽取均匀剩余对 $`(x_p,y_p)\in(\mathbb Z/p\mathbb Z)^2`$。设 $`I_{jp}=1_{x_p+P_j(y_p)=0\bmod p}`$。在 $`Z_p`$ 中用 $`I_{jp}`$ 代替真实的整除指示得到 $`Z_p^*`$，令 $`S_z^*=\sum_{p\le z}Z_p^*`$。$`\mathbb E I_{jp}=1/p`$，因此模拟增量严格中心化。没有对真实盒上的增量作此断言。

对整数 $`1\le a\le 2r`$，把 $`S_z^a`$ 展开为按有序素数元组 $`(p_1,\ldots,p_a)`$ 求和的 $`\prod_{l=1}^a Z_{p_l}`$。允许同一素数出现多次。每项只依赖于 $`(x,y)`$ 模

```math
 q=\prod_{p\in\{p_1,\ldots,p_a\}}p\le z^a\le N^{1/(5D)}.
```

在完整模 $`q`$ 剩余对上，CRT 保证各个不同素数的剩余对独立，而重复的素数仍共用同一对。这恰是模拟矩的对应项。第九节的周期估计乘上该项的模上界 $`(hT/\sqrt L)^a`$ 后，单项误差至多 $`O_{\mathbf P}((q/M)(hT/\sqrt L)^a)`$。元组数又至多 $`z^a`$，于是

```math
 \left|\mathbb E_V S_z^a-\mathbb E(S_z^*)^a\right|
 \ll_{\mathbf P} M^{-1}z^{4r}(2hT)^{2r}
 \ll_{\mathbf P} N^{-3/(5D)}(2hT)^{2r}
 \ll_{\mathbf P} N^{-1/(2D)}. \tag{4}
```

这里 $`z^{4r}`$ 分成两份 $`z^{2r}`$，分别来自周期长度和元组个数。写成 $`N`$ 的幂就是 $`-1/D+2/(5D)=-3/(5D)`$。由于 $`2r\log(2hT)=o(\log N)`$，用掉 $`1/(10D)`$ 的余量足以支付系数增长。若把原来两个长度都是 $`N`$ 的线性盒估计照搬过来，就会把周期误差中的 $`M`$ 错写为 $`N`$。

### 11.3 用 Bernstein 界把有限阶矩变成特征函数

写 $`B_0=hT/\sqrt L`$，每个 $`|Z_p^*|\le B_0`$。Cauchy–Schwarz 给

```math
 v_p=\mathbb E(Z_p^*)^2\le\frac{h}{L}\sum_j t_j^2\mathbb E(I_{jp}-1/p)^2
 \le\frac{h^2T^2}{pL},\qquad V_1=\sum_{p\le z}v_p\le2h^2T^2.
```

先证所需的 Bernstein 不等式。若 $`V_1=0`$ 则 $`S_z^*=0`$ 几乎处处。否则取 $`0<\lambda<3/B_0`$，利用中心化、$`m!\ge2\cdot3^{m-2}`$（$`m\ge2`$）和 $`|\mathbb E(Z_p^*)^m|\le v_p B_0^{m-2}`$ 得

```math
 \mathbb E\exp(\lambda Z_p^*)\le
 1+\frac{\lambda^2 v_p}{2(1-\lambda B_0/3)}
 \le\exp\left(\frac{\lambda^2 v_p}{2(1-\lambda B_0/3)}\right).
```

对素数相乘，再乘 $`\exp(-\lambda v)`$ 估上尾，取 $`\lambda=v/(V_1+B_0v/3)`$。下尾同理。比较 $`V_1`$ 与 $`B_0v/3`$ 的大小即得

```math
 \Pr(|S_z^*|\ge v)\le
 2\exp\{-v^2/[2(V_1+B_0v/3)]\}
 \le 2e^{-v^2/(4V_1)}+2e^{-v/(4B_0)}.
```

乘 $`2rv^{2r-1}`$ 在正半轴上积分，第一项代换 $`w=v^2/(4V_1)`$，第二项代换 $`w=v/(4B_0)`$，得

```math
 \mathbb E|S_z^*|^{2r}\le 2(4V_1)^r r!+2(4B_0)^{2r}(2r)!.
```

除以 $`(2r)!`$ 后，利用 $`r!/(2r)!\le r^{-r}`$ 及 $`r\le L`$，右边至多 $`4(16h^2T^2/r)^r`$。两边的特征函数都在实轴上 Taylor 展开至 $`2r-1`$ 阶，积分余项的模至多 $`|v|^{2r}/(2r)!`$。模拟量余项用刚算的界，原变量余项用 (4) 的第 $`2r`$ 阶，因为实数的偶次幂等于绝对值的偶次幂。多项式部分按 (4) 逐项估计，$`1/a!`$ 的和至多 $`e`$。故

```math
 |\mathbb E_V e^{iS_z}-\mathbb E e^{iS_z^*}|
 \ll_{\mathbf P} N^{-1/(2D)}+(16h^2T^2/r)^r. \tag{5}
```

$`r/T^2\to\infty`$ 且 $`r\log(r/(16h^2T^2))\gg L^{1/8}\log L`$，乘内盒体积后仍胜任意负 $`L`$ 幂。

## 十二、模素数的根数给出协方差

令 $`\rho_{ij}(p)`$ 为差多项式 $`P_i-P_j`$ 在模 $`p`$ 下的根数，$`i\ne j`$。固定一根 $`y_p`$，使两槽同时整除的 $`x_p`$ 唯一。因而有精确等式

```math
 \mathbb E(I_{ip}I_{jp})=\frac{\rho_{ij}(p)}{p^2},\qquad
 \operatorname{Cov}(I_{ip},I_{jp})=\frac{\rho_{ij}(p)-1}{p^2}.
```

非零整数多项式只有有限多个素数整除其全部系数。其余素数下，非零域多项式的根数不超过次数，所以协方差绝对值至多 $`D/p^2`$。例外素数下根数为 $`p`$，协方差为 $`(p-1)/p^2`$，如差为 $`5y`$ 且 $`p=5`$ 时就不能沿用 $`D=1`$ 的界。有限个例外不妨碍绝对可和。对 $`(0,y,y^2)`$，$`y`$ 和 $`y^2`$ 各只有零根，$`y^2-y`$ 的两根为 $`0,1`$，在 $`p=2`$ 也一样。所以三个交叉协方差依次为 $`0,0,1/p^2`$。

把方差写开有

```math
 V_1=\frac1L\sum_jt_j^2\sum_{p\le z}(1/p-1/p^2)
 +\frac2L\sum_{i<j}t_i t_j\sum_{p\le z}\frac{\rho_{ij}(p)-1}{p^2}.
```

第一项中，倒素数和为 $`L+O_{\mathbf P}(\log L)`$，平方倒数和有界。第二项中每对槽的素数和有界。因而

```math
 V_1=\|t\|_2^2+O_{\mathbf P}(T^2\log L/L),\qquad
 \sum_{p\le z}\mathbb E|Z_p^*|^3\le B_0V_1\ll_{\mathbf P}T^3/\sqrt L.
```

对每个 $`p`$ 取均值零、方差 $`v_p`$ 的正态变量 $`G_p`$，各自独立，零方差就取常数零。将 $`\exp(iu)`$ 展到二阶，期望的常数、一次、二次项都匹配。余项满足

```math
 |\mathbb E e^{iZ_p^*}-e^{-v_p/2}|
 \le \tfrac16(\mathbb E|Z_p^*|^3+\mathbb E|G_p|^3)
 \ll\mathbb E|Z_p^*|^3,
```

因为 $`\mathbb E|G_p|^3\ll v_p^{3/2}\le\mathbb E|Z_p^*|^3`$。特征函数模长至多一，逐素数比较乘积时损失至多误差之和。最后用 $`|e^{-a/2}-e^{-b/2}|\le|a-b|/2`$（$`a,b\ge0`$）得

```math
 |\mathbb E e^{iS_z^*}-e^{-\|t\|_2^2/2}|
 \ll_{\mathbf P}T^3/\sqrt L+T^2\log L/L.
```

合并 (3) 至 (5)，将内盒体积乘入，误差为

```math
 \ll_{\mathbf P}(2T)^h\left(
 \frac{T\log L+T^3}{\sqrt L}+\frac{T^2\log L}{L}
 +N^{-1/(2D)}+\left(\frac{16h^2T^2}{r}\right)^r\right).
```

给出一个可逐项代入的比较。取 $`\epsilon=1/(24(h+3))`$，充分大时 $`T,\log L\le L^\epsilon`$。前三项含体积后至多常数乘 $`L^{-1/2+(h+3)\epsilon}=L^{-11/24}`$，另两项由第十一节可忽略。再加外盒误差后总计 $`\ll_{\mathbf P}L^{-1/3}`$。余下的高斯积分分坐标计算，每个坐标为

```math
 (2\pi)^{-1}\int_{\mathbb R} e^{-t^2/2}e^{-itu}\,dt=(2\pi)^{-1/2}e^{-u^2/2}.
```

将上式左边记为 $`g(u)`$，微分后对 $`t`$ 分部积分得 $`g'(u)=-ug(u)`$，初值由高斯积分确定。全程格点仅出现在模长一的因子 $`e^{-it\cdot u}`$ 内，故所有 $`\mathbf a\in\mathbb Z^h`$ 一致。由此完成 F3。若要数原盒里的有效点，将条件概率乘 $`\nu NM`$。没有把任意步权带入小频率的周期测试，因此这里的局部极限保持无权。

## 十三、混合同次族尚缺哪一步

最后回到表里的最后一行。$`(y^3,y^3+y^2,y^3+2y^2+y)`$ 在 $`\mathbb Q`$ 上线性无关，依次比较 $`y,y^2,y^3`$ 的系数即可验证。若取零号槽为基，余项次数为 $`(3,3,3)`$。若取后三槽之一为基，余项次数重排后为 $`(2,2,3)`$。只有零号槽满足满尺度条件。三个三次槽有短差，所以第四节已经排除它们的 $`m_0`$ 版本和原模型替换。这个反例使用随尺度改变的转动，不能由此推断 $`\Omega`$ 的联合局部极限失败。

这里可以明确写出一个充分条件。用 [Kravitz–Kuca–Leng 定理 1.6，式 (10)](https://arxiv.org/pdf/2407.08636#page=6) 的一维无权形式，以下 $`V_*`$ 表示固定系数界。取 $`Z=X`$，固定 $`T_0`$ 足够大使 $`M\le T_0(Z/V_*)^{1/D}`$。若 $`M\ge C\delta^{-C}`$ 且 $`|\sum_x\mathbb E_{y\in[M]}\prod_i u_i(x+P_i(y))|\ge\delta Z`$，则每槽有

```math
 Z^{-1}\|u_j\|_{\Box_{\mathcal Q_j}}^{2^{kt}}\ge C^{-1}\delta^C,\quad
 \mathcal Q_j=\big(\operatorname{lc}(P_j-P_i)\,[\pm M^{d_{ji}}]:i\ne j\big)^{\times t},\quad d_{ji}=\deg(P_j-P_i).
```

$`t=O_{D,k}(1)`$，每方向重复 $`t`$ 次，盒范数幂采用对基点求和、每方向独立取两点之差的立方体平均。原文定理 1.1 取 $`M=Z^{1/D}`$，1.6 才允许这里的灵活边长。短方向长度可只有 $`M`$，绝不能一律换成长 $`Z`$。

这里 $`\operatorname{lc}`$ 是首项系数，$`[\pm H]=[-H,H]\cap\mathbb Z`$。具体说，设 $`\mathcal Q_j`$ 的 $`kt`$ 个方向为 $`B_l`$，独立抽取 $`a_l,b_l\in B_l`$，对步长 $`a_l-b_l`$ 的有向立方体乘积取平均，再对基点在 $`\mathbb Z`$ 上求和。归一化时最后除以 $`Z`$。

若能对每个还未控制的槽 $`u_j=1_{I_j}e(\alpha A_j)`$，$`|\alpha|\le1/2`$，证明上式左端 $`\ll\exp(-c(\alpha^2 L)^\eta)`$，其中 $`\eta>0`$ 固定，则取 $`\delta=|A_1|/C_0`$，在小尺度分支得到 $`|A_1|\ll M^{-1/C}`$，另一支给 $`|A_1|\ll\exp(-c'(\alpha^2 L)^\eta)`$。与已知槽合并，只需在第十节把 $`E`$ 增大到至少 $`1/\eta`$，后面的小频率证明原封不动。这说明缺的是混合方向下专门针对这些相位的高阶界。三次例中短方向长 $`M^2`$，长方向长 $`M^3`$。按短方向切块之后，最长位移仍可跨过约 $`M`$ 个块。配套稿定理 D(ii) 的长度损失此时与 $`\log M`$ 同阶，远大于 $`L`$。第六节的短窗定理只检验线性相位，也不足以直接控制这些立方体。

## 十四、与已知结果的关系和有限复核

[MTW 定理 1.2 及其后关于 Liouville 的说明](https://arxiv.org/pdf/2405.12190#page=3) 在有一个满尺度槽时，已经为完整的 Möbius 或 Liouville 乘积提供任意固定负对数幂的节省。非负位移下，其 $`x`$ 的上界从 $`M^D`$ 换到 $`N`$ 只多出比例 $`O_D(1/M)`$。对负位移须留意原文的偶延拓约定，本手稿直接从其命题 3.1 的任意收缩形式使用零延拓。完整乘积的对数节省不自动给出删去最高槽以后的每个子积。这里在不同次数情形将 Teräväinen 的步权定理、Shao–Wang 的非基槽逆定理和 MRT v3 的短指数和串联，专门补上了低次槽。与配套论文 02 推论 6 的自由等差数列情形相比，内盒要支付 $`M`$ 所决定的周期误差，同一素数下两槽的交集也要改用多项式根数。以上是对所列论文的限定比较，不作历史优先权判断。

可对照[确定性脚本](scripts/verify.py)和[输出日志](scripts/verify.log)手算下列数据。在 $`N=100000,M=316`$ 的全盒中共有 $`31600000`$ 个点。对每个正整数 $`n`$，把每一个满足 $`p^a\mid n`$ 的素数幂计数一次，得 $`\Omega(n)`$。记 $`H(a,b,c)`$ 为 $`(x,x+y,x+y^2)`$ 的三个计数为 $`(a,b,c)`$ 的点数，则

```math
 \sum_{a,b,c}H(a,b,c)=31600000,\quad
 \sum_{a,b,c}(-1)^{a+c}H(a,b,c)=856,\quad
 \sum_{a,b,c}(-1)^{a+b+c}H(a,b,c)=-1270.
```

平方对直方图由中间坐标求和得到，符号向量按各坐标奇偶汇总。模素数检查可以先数根、再枚举所有剩余对，分别得到第十二节等式的两边。矩误差中 $`2r`$ 个素数取值的成本和 $`2r`$ 个素数决定周期的成本各占 $`1/(5D)`$，可单独用分数验证。这样的检查能够揭示漏掉的系数、边界和归一化错误。有限枚举不验证渐近常数、外部定理或高频衰减。本手稿未作 Lean 4 形式化，也没有独立同行评议的声明。结论始终在两个自由变量上平均，不导出固定步长或固定目标的逐点估计。
