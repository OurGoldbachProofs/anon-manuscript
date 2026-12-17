# 把失败压到一条商直线上

**OurGoldbachProofs · 工具 14 · 非 CM 椭圆曲线的约化满射与固定单点选择**

在纸上画一个二维向量空间。先放进 Frobenius 减恒等的两列，再放进各个分点的平移列。所有列挤在一条线上时，约化群还缺一个方向。把这条线压成零，商上的仿射作用就只剩恒等。计数时最划算的地方在于，指定商上作用以后，次数和固定点数同时变大，二者的比却只有直线条数。

再画两条关于截断指数的直线，一条斜率为 2，另一条斜率为 $`-(1+2/r)`$。秩七时交点在误差允许的水平线下方。秩六时恰好碰线，只能保留常数。此时每个失败素数只选一枚见证，把见证相对临界尺度的位置分别送入显式公式和格点求和。这就是从定理 A 到定理 B 的转折。定理 C、D 则在每个素数上追问，过了小筛的名单里还能被划掉多少人。

2026-12-13 · 约化指标与局部筛 · 固定 $`E/\mathbb Q`$，固定自由子群 $`\Gamma`$，自然密度均相对于有理素数。记 $`E_p=E(\mathbb F_p)`$。用 $`\Gamma_p`$ 表示 $`\Gamma`$ 的约化，$`I_p=[E_p:\Gamma_p]`$，$`N_p=\lvert E_p\rvert =p+1-a_p`$。$`\pi_{E,\Gamma}(X)`$ 计 $`p\le X`$ 中好约化且 $`I_p=1`$ 的素数。用 $`\ell`$ 表示指标的素因子，另留 $`q`$ 给张量构造的数位素数。

## 0　结论与适用范围

**定理 A 的通用完整密度公式从 $`r=7`$ 开始。** 更精确地，若 $`E`$ 非 CM，$`\Gamma`$ 的秩为 $`r\ge7`$，则对每个 $`\varepsilon>0`$，

```math
 \boxed{\quad \pi_{E,\Gamma}(X)=D_\Gamma\,\operatorname{Li}(X)
 +O_{E,\Gamma,\varepsilon}\!\left(X^{1-\kappa_r+\varepsilon}\right),
 \qquad \kappa_r=\frac{r-6}{6r+4}.\quad} \tag{0.1}
```

$`D_\Gamma`$ 是 §2 的实际联合 Galois 像给出的常数，可能为零。$`r=7`$ 时 $`\kappa_7=1/46`$。证明见 §§2–4。这个阈值对应本文核验过的充分条件。其他方法的最优阈值和文献优先权未定。

- **改进来自一个具体的计数恒等式。** 对每条可能的失败直线，既要求商上的线性作用为恒等，也要求商平移为零。由此构造非正规子域，每个指标失败的未分歧素数在其中至少产生 $`\ell^r(\ell-1)`$ 个一次素理想。用该域自己的 Dedekind zeta 就得到平滑逐模误差 $`O(\ell\sqrt X)`$。未用一般 Artin 全纯性。
- **秩 6 可在附加条件下证明正下密度。** 令 $`R`$ 为按 $`h_x=2\widehat h+O(1)`$ 规范化的高度二次型行列式。§5 证明 $`D_\Gamma>(4\sqrt3)^{-2/5}(R^{1/6}/\pi)^{3/5}`$ 足够。曲线 $`y^2+y=x^3-277x+4566`$ 上列出的六个点满足此条件。两个截断指数均为 $`1/4`$，仍未得到一般秩六完整渐近所需的临界窗小量。
- **秩 $`1,2,3,4,5`$ 的幂缺口**依次为 $`5/12,1/4,3/20,1/12,1/28`$。对这些秩的任意给定可容子群，本文没有证明正下密度。

- **定理 B 的加强。** §5.6 用 Cohn–Elkies 对偶多项式把门槛乘以 $`0.881774\ldots`$，并说明何种意义下能谈精确最优。
- **定理 C、D。** §10 先算移动平均，再固定名单。两条曲线的六点族各取任意 13 个模 6 同余的不同参数即可。第一条曲线还可取任意 17 个不同整数。结论都是并集正自然下密度，至少一个固定候选正自然上密度。17 的最小性限于 (B1) 配 (A1)。

- **分类。** 对原问题的缺口归 Type B。下文 Type A 逐一标注被反例排除的弱化命题。形式模型从不冒充真实椭圆曲线。没有推导出这些已证定理的合取在逻辑上不能蕴含原猜想。

**定理输入。** 直接用 [OpenAI 数学论文集](https://github.com/openai/math) 中 2026 年 12 月的 Dedekind ERH 定理（384）及其 ERH/main.tex 第 11456–11639 行的 `cor:short`。有效截断 Vojta 定理（383，Theorem A）用于分母讨论及附带的 (10.1)，四个主定理均不依赖这一步。

## 1　文献里的四种密度结论

历史栏中的 GRH、AHC 分别是原论文的解析假设和 Artin 全纯性假设。本文直接使用 Dec-12 的 Dedekind ERH，包括对非正规数域的情形。全程区分 $`S`$ 本身有密度、$`S`$ 含给定密度的子集、下界 $`\gg X/\log^2X`$、有限候选中至少一人成功。

| 原始资料 | 核实的范围 | 对本题的意义 |
|---|---|---|
| Gupta–Murty，[Compositio 58 (1986), 13–44](https://www.numdam.org/item/CM_1986__58_1_13_0/)，[扫描本](https://mast.queensu.ca/~murty/Gupta-Murty2.pdf) pp.13–16, 35–37 | Thm 1 假设 GRH，CM 最大整环，单点，只计在 CM 域分裂的素数。Thm 2 给若干正性情形。**Thm 3 明印非 CM $`r\ge18`$，GRH 下完整密度**。Thm 5 印的是 CM $`r\ge6`$ 的无条件 $`\gg X/\log^2X`$ 下界，另有有限集合推论 | 不能读成非 CM 无条件秩 18，也不能把 CM 的 6 挪给非 CM。正性叙述须核查局部限制，见下段 |
| Gupta–Murty，[Invent. Math. 101 (1990), 225–235](https://mrammurty-ai.github.io/gupta-murty3.pdf#page=2)，pp.225–226，[§5](https://mrammurty-ai.github.io/gupta-murty3.pdf#page=9) | Thm 1 在二挠点未全有理时给无条件循环性下界 $`\gg X/\log^2X`$。Thm 2 对 CM 惰性素数、$`r\ge2`$，GRH 下给至少 $`(1-\log 2-\varepsilon)\delta'(\Gamma)`$ 的子集密度。Thm 3 对 CM $`r\ge6`$，GRH 下给全密度。**Thm 4 非 CM $`r\ge7`$**，GRH 下含密度 $`(1-\log(20/9)-\varepsilon)\delta(\Gamma)`$ 的子集，加 AHC 后换为 $`(1-\log(4/3)-\varepsilon)\delta(\Gamma)`$ | §5 另述非 CM 全密度门槛 GRH $`18`$，GRH 加 AHC $`11`$。Thm 4 的两个比例都小于 1 |
| [Akbary–Ghioca–V. K. Murty, Reductions of points on elliptic curves](https://personal.math.ubc.ca/~dghioca/papers/lt_revision.pdf)，pp.1–3，Thms 1.2, 1.4 | 导言转述非 CM $`\ge19`$。他们自己的结论是对任意 $`f(p)\to\infty`$，密度一有 $`\lvert\Gamma_p\rvert\ge p/f(p)`$，非 CM 的条件为 $`r>18`$ 且某一无限阶点的所有 $`K_m(P)`$ 满足 GRH，另加 AHC 时为 $`r>10`$。CM 最大整环为 $`r>5`$ 及相应 GRH | 两个秩阈值及结论不可混用。1986 定理字面以原件为准 |
| [Akbary–V. K. Murty, Prop. 1.2, Thm 1.3](https://www.cs.uleth.ca/~akbary/npr.pdf) | 任意曲线给 $`p^{r/(r+2)-\epsilon(p)}`$ 密度一下界，其中 $`p^{\epsilon(p)}`$ 单调趋于无穷。把减号变为加号的定理限于 CM | p.3 明确指出非 CM 群阶的 Brun–Titchmarsh 问题 |
| [Cojocaru, Question 3, Thm 3](https://www.alinacarmencojocaru.com/cojocaru-CNTA-2004.pdf#page=9)，[Jones–Lee, pp.803–805](https://ems.press/content/serial-article-files/52741)，[Jones–Pappalardi–Stevenhagen, Thm 1.2, §8](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/locally-imprimitive-points-on-elliptic-curves/FBEB9EA77B0CBC3EF462666C911C7E8E) | Serre 的循环性及 Murty 1983 的证明、CM 情形、进展与等差数列障碍，同指定点生成有区别。JPS 研究局部非本原性及复合层障碍 | 非挠、全局本原、可循环约化这几个条件不能互相替换。保留联合有限层 |
| [Bhargava, Hexagon 2610.00294v1, Thms 1–2](https://hexagonmath.org/pdf/2610.00294v1) | Thm 1 对 $`y^2=x^3-2x,\ P=(2,2)`$ 计 $`p\equiv3\bmod8`$，在论文所需的零点半平面下给正下密度。Thm 2 扩至有附加条件的 CM 对 | 一例的正下密度与所有 CM 点、所有素数上的完整渐近式有别。这里限于非 CM |
| [Virdol 2016](https://doi.org/10.1215/21562261-3664896)，[Hess–Tomczak](https://arxiv.org/abs/2212.03386) | 维数 $`g`$ 的商群至多有 $`2g-1`$ 个循环分量 | $`g=1`$ 只要求商为循环群，允许非平凡商。不能用于消去本题的余维一失败 |
| [Murty–Naik, arXiv:2608.21573v1](https://arxiv.org/pdf/2608.21573) | 乘法群，特别是整数 2。式 (3) 的大筛是所假设的输入 | §9 给出需要的椭圆版本的量级 |

**原文本身的两个检查。** GM86 Lemma 15 已处理 $`g=1`$ 的秩条件。其 p.37 在 $`r=18`$ 边界简写为调用 Brun–Titchmarsh，但 $`\ell\mid N_p`$ 一般不给固定的 $`p\bmod\ell`$。本文不依赖这一步，§3 的估计在 $`X^{1/10}\log^A X`$ 附近有严格幂余量，足以补齐。另一个问题是 GM86 Thm 5 若逐字用于任意 CM 自由子群则缺正性条件。例如在有有理二挠的曲线上取 $`\Gamma=2\Gamma_0`$，所有好奇素数处都不可能满射。更一般地，只要存在固定素数的局部障碍就不能给正下界。此为对无条件正性推理的检验，并未断言某特定 CM 曲线有给定高秩。

**容易误判的论证。** [Carella, 1703.06806v1](https://arxiv.org/pdf/1703.06806v1) 中用非平凡特征项作误差的思路可直接校验。即使 $`E_p=\langle T\rangle`$ 阶 $`n`$，$`P=kT`$，$`e(x)=\exp(2\pi i x)`$，也有

```math
 \frac1n\sum_{m\in(\mathbb Z/n)^\times}\sum_{j=1}^{n-1}e(j(m-k)/n)
 ={\mathbf{1}}_{(k,n)=1}-\frac{\varphi(n)}n .
```

在非生成点上误差恰抵消主项。把内层改成与 $`j`$ 无关的常数或用整段 Hasse 区间代替实际 $`N_p`$ 都不能证明所需抵消。

## 2　局部判据、精确常数、筛与尾

### 2.1　群与纠缠

取 $`V=E[\ell]\simeq\mathbb F_\ell^2`$，选 $`[\ell]Q_i=P_i`$。写

```math
 K_\ell=\mathbb Q(E[\ell],Q_1,\ldots,Q_r),\qquad
 \sigma\longmapsto(g,v_1,\ldots,v_r),\quad v_i=\sigma Q_i-Q_i.
```

乘法为 $`(g,v)(g',v')=(gg',v+gv')`$。换 $`Q_i`$ 仅改变 $`v_i`$ 一个 $`(g-1)V`$ 中的元。好约化且 $`p\ne\ell`$ 时点延拓为局部整数截面，乘 $`\ell`$ 有限 étale，故 $`K_\ell`$ 在此处不分歧，连 $`P_i`$ 有坐标分母时也成立。

**有限块引理。** 存在有限素数集 $`S`$，其外对任意有限素数集 $`J`$，

```math
 \operatorname{Gal}(K_S\prod_{\ell\in J}K_\ell/\mathbb Q)
 \simeq G_S\times\prod_{\ell\in J}\big(V_\ell^r\rtimes\mathrm{GL}_2(\mathbb F_\ell)\big).
 \tag{2.1}
```

$`K_S`$ 表示合成域，$`G_S`$ 是其实际像。对 $`\ell\notin S`$，令
$`A_\ell=(\ell^2-1)(\ell^2-\ell)=\lvert \mathrm{GL}_2(\mathbb F_\ell)\rvert`$，则
$`\lvert G_\ell\rvert =A_\ell\ell^{2r}\asymp\ell^{4+2r}`$。

**证明。** 用 [Serre 开像定理及其表述](https://arxiv.org/abs/2206.14959)，对充分大 $`\ell`$ 线性像全满。由 Mordell–Weil 有限生成，除有限多个 $`\ell`$，$`P_i`$ 在 $`E(\mathbb Q)/\ell E(\mathbb Q)`$ 线性独立。取 $`\ell\ge5`$。线性部分的核给出 $`V^r`$ 的 $`\mathrm{GL}_2`$ 子模。若为真子模，因标准模简单且自同态环为 $`\mathbb F_\ell`$，有非零线性组合的平移在核上恒为零。该组合的 Kummer cocycle 降至 $`\mathrm{GL}_2`$。对中心元 $`z=-I`$ 比较 $`c(zg)`$ 与 $`c(gz)`$ 得 $`(z-1)c(g)=(g-1)c(z)`$，故为 coboundary。于是相应点有有理 $`\ell`$ 分点，矛盾。

把 $`S`$ 取为所有不超过充分大常数的素数，覆盖坏约化、上述例外和 2、3。按递增次序添入新素数 $`\ell`$。此前合成域的次数与 $`\ell`$ 互素，因为较小素数 $`s`$ 的群阶只含 $`s,s-1,s+1`$ 的素因子，且 $`\ell\ge5`$。交域对应 $`G_\ell`$ 的素于 $`\ell`$ 的商，必杀平移群与初等幺幂矩阵生成的 $`\mathrm{SL}_2`$。只剩行列式，交域包含于 $`\mathbb Q(\mu_\ell)`$。此前域在 $`\ell`$ 不分歧而后者在 $`\ell`$ 全分歧，交域平凡。归纳即得。$`\Box`$

### 2.2　局部失败条件

令 $`p\ne\ell`$ 为好素数，$`g`$ 为算术 Frobenius 的线性部分。有限群商 $`E_p/\Gamma_p`$ 的阶被 $`\ell`$ 整除当且仅当其模 $`\ell`$ 商非零。Kummer 映射把 $`E_p/\ell E_p`$ 同构到 $`V/(g-1)V`$。的确，取一个分点作 Frobenius 差，其类为零等价于有有理分点，且两边基数都为 $`\lvert \ker(g-1)\rvert`$。因此

```math
 C_\ell=\{(g,v):\operatorname{rank}[g-I\mid v_1\mid\cdots\mid v_r]<2\},
 \qquad \ell\mid I_p\ \Longleftrightarrow\ \mathrm{Frob}_p\in C_\ell . \tag{2.2}
```

在非满像时取交。若 $`\operatorname{rank}(g-1)=1`$，条件正是所有 $`v_i\in(g-1)V`$。若 $`g=I`$，条件是所有 $`v_i`$ 张成维数至多一。反例 $`g=I,\ v_1=(1,0)`$、其余为零，在每个特征都失败，却不满足“全在像中”。反之 $`v_1,v_2`$ 为一组基时不失败。秩一时 $`g=I`$ 总失败。

逐条固定 $`L\subset V`$，要求 $`(g-I)V\subseteq L`$。以 $`L`$ 为第一坐标，矩阵是 $`\left(\begin{smallmatrix}a&b\\0&1\end{smallmatrix}\right)`$，$`a\ne0`$。去单位元后像唯一确定这条直线。因此线性部分秩差一的矩阵共
$`(\ell+1)(\ell(\ell-1)-1)=\ell^3-2\ell-1`$ 个。$`g=I`$ 时秩至多一的平移组共 $`1+(\ell+1)(\ell^r-1)`$ 个。合并得

```math
 \lvert C_\ell\rvert =(\ell^3-\ell)\ell^r-\ell,\qquad
 \boxed{\delta_r(\ell)=\frac{1}{(\ell-1)\ell^r}
                  -\frac{\ell}{A_\ell\ell^{2r}}.} \tag{2.3}
```

满像下 $`\delta_r(2)=2^{-r}-1/(3\cdot4^r)`$，$`r=1,2`$ 依次为 $`5/12,11/48`$。一般 $`\delta_r(\ell)\sim\ell^{-r-1}`$。实际二层必须核像。去掉所有点，只看 $`\ell\mid N_p`$，得到

```math
 b_\ell=\frac{\ell^3-2\ell}{A_\ell}=\frac{\ell^2-2}{(\ell-1)(\ell^2-1)}
 =\ell^{-1}+O(\ell^{-2}). \tag{2.4}
```

### 2.3　精确容斥

记 $`\mathcal P`$ 为好素数集，$`R_y=\prod_{\ell\le y}\ell`$。对任何 $`X,y`$ 有整数恒等式

```math
 \pi_{E,\Gamma}(X)
 =\sum_{d\mid R_y}\mu(d)\#\{p\in\mathcal P:p\le X,\ d\mid I_p\}
 -\#\{p\in\mathcal P:p\le X,\ (I_p,R_y)=1,\ P^+(I_p)>y\}, \tag{2.5}
```

其中 $`P^+(1)=1`$。$`y\ge(\sqrt X+1)^2`$ 时尾为空。若 $`\ell=p\ge7`$ 且 $`p\mid I_p`$，则 $`N_p<2p`$，只能 $`N_p=p,\ \Gamma_p=0`$，因而 $`P_1`$ 归零，仅有限多处。对随参数移动的点，改为逐个删除 $`p\le y`$ 或用 §10 的大素数线性计数，不能偷用一个随点而变的 $`O(1)`$。

对平方自由 $`d`$，$`\delta(d)`$ 为合成域中所有 $`\ell\mid d`$ 同时失败的比例，$`\delta(1)=1`$。由 (2.1)–(2.3)，

```math
 D_\Gamma=\sum_{d\ge1}\mu(d)\delta(d)
 = \frac{\#\{g\in G_S:\ \forall\ell\in S,\ g_\ell\notin C_\ell\}}{\lvert G_S\rvert }
    \prod_{\ell\notin S}(1-\delta_r(\ell)). \tag{2.6}
```

级数绝对收敛，域外乘积严格正。称有限块分子非零为**可容**。若不可容，除有限素数外无解。对任意秩，固定 $`y`$ 用 Chebotarev 再令 $`y\to\infty`$ 给 $`\limsup\pi_{E,\Gamma}(X)/\pi(X)\le D_\Gamma`$。等号型渐近式等价于 (2.5) 的**已通过小筛**的尾对 $`X`$ 取上极限、再令 $`y\to\infty`$ 后相对密度为零。去掉小筛条件的尾为零是较强的充分条件。下文在 $`(X/2,X]`$ 上把该尾按 $`(y,L_1],(L_1,L_2],(L_2,2X]`$ 分拆，允许端点用对数因子微调，最后按二分区间求和。

## 3　从 Dedekind ERH 到小素数截断

### 3.1　统一误差与原始预算

若 $`F`$ 是涉及平方自由层 $`d`$ 的子域，$`n_F=[F:\mathbb Q]`$，则

```math
 n_F^{-1}\log \lvert D_F\rvert \ll_{E,r}\log(2d). \tag{3.1}
```

事实上正规合成域 $`K`$ 次数至多 $`d^{4+2r}`$，只在 $`d`$ 与固定坏素数分歧。局部不同理想指数上界 $`e-1+e v_p(e)`$ 给 $`\log\lvert D_K\rvert /[K:\mathbb Q]\le\sum_{p\ {\rm ram}}\log p+\log[K:\mathbb Q]`$，再用判别式塔公式。此界也对任意选取的有理点一致。

具体把上层写成 $`L`$、基域写成 $`F`$。设 $`L/F`$ 有限 Galois，$`C`$ 为一个共轭类，比例 $`\delta_C`$。令 $`n_L=[L:\mathbb Q],H_L=\log(2\lvert D_L\rvert )`$。只取范数为有理素数且与 $`D_L`$ 互素、Frobenius 在 $`C`$ 中的基域素理想。对 $`x\ge2,0<\eta\le1`$ 及固定 $`w\in C_c^\infty((0,1))`$ 有

```math
\delta_C^{-1}\sum_{\mathfrak p}w\left(\frac{N\mathfrak p-x}{\eta x}\right)\log N\mathfrak p
=\eta x\int_0^1w+O_w\left(\sqrt x(H_L+n_L\log(1/\eta))\right).
```

下面沿原证明检查常数随域变化的地方。

- **L11524–11535。** 取 $`g\in C,U=\langle g\rangle,B=L^U`$。$`D(s)=-\sum_{\chi\in\widehat U}\overline{\chi(g)}L'_B/L_B(s,\chi)`$。使用原始 Hecke 函数，乘积恰为 $`\zeta_L`$。开带内各因子全纯，计重零点的绝对和一次性由 $`\zeta_L`$ 控制。没有再乘 $`\lvert U\rvert`$。L11456–11473 对一般 Artin 函数只定位零和极点，足敷此用。
- **L11537–11551。** $`u=e^v`$ 后支撑长 $`O(\eta)`$，在 $`-1/2\le\sigma\le2`$，$`j`$ 阶导数的 $`L^1`$ 范数为 $`O_{j,w}(\eta^{1-j})`$。取 $`j=0,3`$ 得 $`\lvert M(\sigma+it)\rvert \ll_w\eta(1+\eta \lvert t\rvert )^{-3}`$。从 2 移至 $`-1/2`$，水平段可逐固定域、固定 $`\eta`$ 选避零高度。ERH L1851–1872 的有限阶 Hadamard 论证给避零段多项式增长，任意次分部积分足以送零。此处没有留下依场变化的截断误差。$`s=1`$ 仅平凡特征有正留数 $`xM(1)=\eta x\int w`$，非平凡零点按重数取负号和单位模权。
- **L11553–11574。** $`\Xi_L=s(s-1)\Lambda_L`$ 关于 $`1/2`$ 偶对称，配对 Hadamard 乘积去掉线性指数，中心零单列。$`2+it`$ 处实部对数导数至多绝对常数乘 $`H_L+n_L\log(2+\lvert t\rvert )`$。Euler 对数导数由 $`n_L(-\zeta'/\zeta)(2)`$ 控制，Gamma 移位只有固定种类。每个 $`\lvert \Im\rho-t\rvert \le1`$ 的实部贡献至少 $`1/5`$。所需的是单位区间零点数上界，没有调用额外的零密度假设。两侧单位段按 $`\eta(1+\eta\lvert t\rvert )^{-3}`$ 求和，使用 $`\log(2+\lvert t\rvert )\le\log(1/\eta)+\log(2+\eta\lvert t\rvert )`$ 和 Minkowski 的 $`n_L\ll H_L`$（含 $`\mathbb Q`$）。所得为 $`\ll_w\sqrt x(H_L+n_L\log(1/\eta))`$。
- **L11576–11589。** 穿过的平凡零仅可能在 0，各因子阶数总和 $`O(n_L)`$。$`M`$ 整，故没有 $`\log x`$ 的重极点项。新直线上函数方程移至 $`3/2`$，距 Gamma 极点有固定余量。$`\prod_\chi(D_BN\mathfrak f_\chi)=D_L`$ 且 $`\lvert U\rvert n_B=n_L`$，故新线代价 $`\ll_w x^{-1/2}(H_L+n_L\log(1/\eta))`$。
- **L11591–11601。** 对 $`p^j`$，每个剩余次数 $`f\mid j`$ 的素理想每个特征至多 $`f\log p`$，合计 $`\le n_L\log p`$。$`j\ge2`$ 包括高剩余次数和真正幂次，Chebyshev 给 $`\ll n_L(\sqrt x+x^{1/3}\log(2x))\ll n_L\sqrt x`$。分歧删除粗估 $`n_L\log D_L`$ 仅于 $`x\ge H_L^2`$ 由所需误差吞下。
- **L11603–11618。** 这是变域时不可漏的一步。在惯性群 $`I\subset U`$ 处，只有对 $`I`$ 平凡的特征贡献，$`U/I`$ 上正交给 $`\lvert U/I\rvert 1_{\{a^j=gI\}}`$。所有原始系数非负。以固定光滑 $`w_+\ge\lvert w\rvert`$ 控制整个删除量，等高线公式给 $`O_w(\eta x+\sqrt x(H_L+n_L\log(1/\eta)))`$。当 $`x<H_L^2`$ 时 $`x<\sqrt x H_L`$。这补上了仅用粗估会出错的范围。
- **L11620–11639。** 上层一次素理想下方必为一次。给定下层 Frobenius $`a`$，满足 $`b^{-1}ab=g`$ 的 $`bU`$ 恰有 $`\lvert Z_G(g)\rvert /\lvert U\rvert`$ 个或零个。乘 $`\lvert U\rvert`$ 得 $`\delta_C^{-1}1_C(a)`$。最终固定非负积分一的 $`w`$，大绝对常数保证误差小于 $`h/2`$，再除以 $`\lVert w\rVert _\infty\log(2x)`$。主式归一、下界和绝对常数均成立。

用 ERH 原文 `cor:short`，L11501–11522。对一个共轭类，平滑 $`\log p`$ 权主项为 $`\delta_C h\int w`$，误差

```math
 O_w\big(\delta_C\sqrt X\{\log(2\lvert D_K\rvert )+[K:\mathbb Q]\log(X/h)\}\big)
```

（这里 $`K/\mathbb Q`$ 正规）。取 $`h\asymp X`$，有限个非负光滑函数覆盖二分区间，除以 $`\asymp\log X`$。对共轭稳定集合相加得上界

```math
 \ll_{E,r} \delta(C)X/\log X+ \lvert C\rvert \sqrt X
 \quad(d\le X^{O(1)}). \tag{3.2}
```

判别式整除的素数另行删除或添加，单层至多固定常数个。若需尖截断渐近，采用经典 Lagarias–Odlyzko–Serre 的 GRH 形式，例如 [AGM Prop. 4.1](https://personal.math.ubc.ca/~dghioca/papers/lt_revision.pdf)，容许额外对数。由 (2.3)，全域直接计数费用 $`\ell^{r+3}`$，截断 $`1/(2r+8)`$，投影到一个 $`P_i`$ 可改为 $`\ell^4`$，因为整体失败蕴含单点失败。此投影用于上界，不将单点主项当成真实的秩 $`r`$ 主项。

若另假设 AHC，[MMS 1988, Cor. 3.7](https://mrammurty-ai.github.io/Murty_ModularFormsChebotarevDensity.pdf) 或 [Zywina, Thms 2.1–2.3](https://pi.math.cornell.edu/~zywina/papers/LTMurty.pdf) 把通常的费用换成 $`\lvert C\rvert ^{1/2}`$，全域为 $`\ell^{(r+3)/2}`$，截断 $`1/(r+5)`$，单点投影为 $`\ell^2`$。这些是比较值。

### 3.2　真正的 Borel 降维

固定一条直线 $`L`$，令 $`H=\operatorname{Stab}(L)=B\ltimes V^r`$，$`[G:H]=\ell+1`$。取

```math
 N=\ker\!\left(H\longrightarrow (V/L)^r\rtimes\mathrm{GL}(V/L)\right),
 \qquad k=[H:N]=\ell^r(\ell-1),\qquad F=K_\ell^N .
```

映射满射，$`N`$ 恰为 $`(g-1)V\subseteq L,\ v_i\in L`$，$`\lvert N\rvert =\ell^{r+1}(\ell-1)`$，$`[F:\mathbb Q]=(\ell+1)k`$。记 $`W(\sigma)`$ 为满足条件的直线数。则

```math
 W=1_{C_\ell}+\ell\,1_{\{e\}},\qquad
 \operatorname{Ind}_{N}^{G}1=kW. \tag{3.3}
```

第一式因列空间维数分别为 $`2,1,0`$ 时有 $`0,1,\ell+1`$ 条线。第二式因 $`G/N\to G/H`$ 每根纤维有 $`k`$ 个元，$`N\triangleleft H`$，某条线被 $`\sigma`$ 固定时，在它上方要么全固定，要么无固定点。注意只对**整个仿射元**为恒等时才扣 $`\ell`$。

若 $`\pi_F^{(1)}`$ 只计有理素数之上的一次素理想，并作同样的坏素数删除，未分歧纤维上一次素理想数等于固定陪集数。因此

```math
 \boxed{\quad \pi_{C_\ell}=\frac{\pi_F^{(1)}}k
                    -\frac{\ell}{\lvert G\rvert }\pi_{K_\ell}^{(1)}.\quad} \tag{3.4}
```

主项正好为 (2.3)。两项都有 Dedekind zeta。把 `cor:short` 用到 $`F/F`$ 和 $`K_\ell/K_\ell`$ 的平凡扩张，或上界直接丢掉负项，在 $`\ell\le 2X`$ 得

```math
 \#\{X/2<p\le X:\ell\mid I_p\}
 \ll \frac{X}{\ell^r(\ell-1)\log X}+\ell\sqrt X . \tag{3.5}
```

新增删除的判别式素数由 (3.1) 前的分歧说明控制。尖截断版本为
$`\delta_r(\ell)\operatorname{Li}(X)+O_{E,r}(\ell\sqrt X\log(2X\ell))`$，由 [Grenié–Molteni 的素理想定理](https://doi.org/10.1090/mcom3031)、(3.1)、分部求和即得。具体地，$`\psi_F(x)-x\ll\sqrt x\log x(\log(2\lvert D_F\rvert )+n_F\log x)`$，去掉所有范数是 $`p^a,\ a\ge2`$ 的项至多 $`O(n_F\sqrt x\log x)`$，一次项归一后费用为 $`(\ell+1)+\ell`$。

**全纯性审查。** 只引用可解性尚不足以调用一般 AHC。这里的 $`H`$ 实际上超可解。平移空间逐个用 $`0\subset L\subset V`$ 作不变旗，商 $`B`$ 有正规幺幂群和阿贝尔对角商，可细化为循环素阶因子。也可不引用超可解群的单项式定理，直接把不可约表示限制到平移群，按权分解。$`B`$ 在出现的权上传递，固定一权的惯性群为 $`V^r\rtimes B_\lambda`$，该权可在 $`B_\lambda`$ 上平凡延拓。对应权空间扭去该权后是 $`B_\lambda`$ 的不可约表示。$`B_\lambda`$ 的正规幺幂部分阶为 $`1`$ 或 $`\ell`$，商阿贝尔。再取幺幂权，若非平凡，其稳定子在对角商中只能为标量，稳定子阿贝尔，若平凡则直接经阿贝尔商。两次诱导均得到由一次特征诱导的表示。由 Artin 诱导相容与 Hecke 理论，这批不可约表示的非平凡 $`L`$ 函数确有所需全纯性。诱导到 $`G`$ 的整体函数也有相应性质，不推出其每个不可约组成分量全纯。

**代价区别。** 仅知每个坏元可共轭进 $`H`$，并对 $`N\subset H`$ 用一般平方根类数误差，会付基域次数 $`\ell+1`$ 乘 $`\lvert N\rvert ^{1/2}`$，即 $`\ell^{(r+4)/2}`$。相应截断为 $`1/(r+6)`$，投影秩一后为 $`1/7`$。若用整个 $`C_\ell\cap H`$，其基数为 $`2\ell^{r+1}(\ell-1)-\ell`$，只改变常数。事实上另有 $`\ell`$ 条线 $`L'\ne L`$，对每条要求 $`g`$ 在 $`L`$ 上为恒等、在 $`L'`$ 上为非零标量，所有平移在 $`L'`$，扣掉已计的仿射单位元，贡献 $`(\ell-1)\ell^r-1`$。真正节省的是 $`H/N`$ 中只计单位元，即 $`F/K_\ell^H`$ 中完全分裂。等价的 (3.4) 还给出过计校正，不需要把一般 AHC 加到输入中。

### 3.3　截断表与一个专门的最优性检验

若逐模误差为 $`\sqrt X\,\ell^b`$ 乘对数，累加的幂边界是 $`1/(2(b+1))`$。这里“截断”指能把**误差和**做成 $`o(\pi(X))`$ 的幂上确界，并不自动包含等号。由 (3.5) 和素数定理，

```math
 \sum_{y<\ell\le Z}\#\{p\asymp X:\ell\mid I_p\}
 \ll \frac X{\log X}\sum_{\ell>y}\frac1{(\ell-1)\ell^r}
       +\frac{\sqrt X Z^2}{\log(2Z)} . \tag{3.6}
```

$`Z=X^{1/4}/u(X)`$，$`u\to\infty`$ 任意慢增即可。历史上的 $`1/10`$ 与 $`1/6`$ 来自单点投影后 $`b=4,2`$。GM90 §5 另取一个分点的域，至少 $`\ell`$ 个一次素理想抵消约 $`\ell^2`$ 的次数，主项约 $`1/\ell`$，在上界 $`2/9`$ 前损失 $`\log((2/9)/(1/10))`$ 或 $`\log((2/9)/(1/6))`$。式 (3.3) 使同样的线性费用配上可求和主项。

| $`r`$ | 全域直接 ERH | 投影 ERH | 全域一般 AHC 预算 | 投影加 AHC | 商直线 ERH $`\alpha_1`$ | 高度 $`\alpha_2`$ | $`\alpha_2-\alpha_1`$ | 严格重叠 |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 1 | 1/10 | 1/10 | 1/6 | 1/6 | 1/4 | 2/3 | 5/12 | 否 |
| 2 | 1/12 | 1/10 | 1/7 | 1/6 | 1/4 | 1/2 | 1/4 | 否 |
| 3 | 1/14 | 1/10 | 1/8 | 1/6 | 1/4 | 2/5 | 3/20 | 否 |
| 4 | 1/16 | 1/10 | 1/9 | 1/6 | 1/4 | 1/3 | 1/12 | 否 |
| 5 | 1/18 | 1/10 | 1/10 | 1/6 | 1/4 | 2/7 | 1/28 | 否 |
| 6 | 1/20 | 1/10 | 1/11 | 1/6 | 1/4 | 1/4 | 0 | 相切 |
| 7 | 1/22 | 1/10 | 1/12 | 1/6 | 1/4 | 2/9 | −1/36 | 是 |

**逐特征取绝对值的下界。** 对非负类函数 $`f\ge 1_{C_\ell}`$，写 $`\mu_f=\mathbb E f`$，$`\lambda'(f)=\sum_{\chi\ne1}\lvert \langle f,\chi\rangle\rvert \chi(1)`$。则

```math
                 \lambda'(f)\ge\ell(1-\mu_f). \tag{3.7}
```

由于 $`N\subset C_\ell`$，对 $`N`$ 平均即归结为每个非平凡不可约表示 $`U`$ 满足 $`\dim U^N/\dim U\le1/\ell`$。若平移作用非平凡，其权构成等重的单个线性群轨道。对 $`L^r`$ 平凡要求所有对偶向量消去 $`L`$。秩二权不可能，秩一权恰占 $`1/(\ell+1)`$。若平移作用平凡，$`N`$ 的线性像是非零余向量的稳定子。其置换表示按标量分解为 $`\bigoplus_{\xi}\operatorname{Ind}_B^{\mathrm{GL}_2}\xi(d)`$，$`d`$ 为右下角，$`\xi`$ 遍历乘法特征。Bruhat 两个双陪集给两项内积 $`\mathbf1_{\xi=\xi'}+\mathbf1_{\xi=\xi'=1}`$，因为非平凡双陪集上要在对角群比较两个不同坐标。故非平凡 $`\xi`$ 对应两两不同的 $`\ell+1`$ 维不可约表示，平凡项为常数加一个 $`\ell`$ 维不可约表示。Frobenius 互反给所需界。反向 $`W=\operatorname{Ind}_N^G1/k`$ 的全 Littlewood 费用恰为 $`W(e)=\ell+1`$。

对独立模数的并集，若 $`f`$ 逐点盖住并集，则分别平均掉其他坐标后再用 (3.7)。所计非平凡系数分别只支撑在一个坐标上，彼此不交，故下界为 $`(1-\mu_f)\sum\ell`$。这锁定的是 [Littlewood 复杂度方法](https://arxiv.org/abs/1308.1022) 中付每个特征维数后用三角不等式的预算。它不提供实际素数余项下界。§5 将利用带符号的显式公式与另一种加权，避开由这个预算单独断言端点不可能的错误。

## 4　高度尾与完整密度的证明

对非零 $`z\in\mathbb Z^r`$ 记 $`P_z=\sum z_iP_i`$，$`h(z)=\widehat h(P_z)`$，规范为 $`h_x(P)=2\widehat h(P)+O_E(1)`$。在整极小 Weierstrass 模型写 $`x(P_z)=A_z/B_z^2`$，既约、$`B_z>0`$。在好素数处 $`p\mid B_z`$ 等价于 $`P_z`$ 归零，且 $`\log B_z\le h(z)+O_E(1)`$。若 $`\lvert \Gamma_p\rvert \le Y`$，边长 $`\lfloor Y^{1/r}\rfloor`$ 的闭整点盒有多于 $`Y`$ 个点，故存在 $`\lVert z\rVert _\infty\le Y^{1/r}`$ 的非零关系。对所有这些关系求和得

```math
 \sum_{\lvert \Gamma_p\rvert \le Y}\log p\ll_{E,\Gamma}Y^{1+2/r},\qquad
 \#\{X/2<p\le X:\lvert \Gamma_p\rvert \le Y\}\ll \frac{Y^{1+2/r}}{\log X}. \tag{4.1}
```

不能无条件给所有 $`p\le X`$ 的计数加 $`\log X`$ 分母。若有 $`\ell>L`$ 整除 $`I_p`$，则 $`\lvert \Gamma_p\rvert \le 2X/L`$。故高端为 $`O((X/L)^{1+2/r}/\log X)`$，要得小量需要 $`L/X^{2/(r+2)}\to\infty`$。当 $`r=6`$，在 $`L=cX^{1/4}`$ 切开，两端的相对费用为 $`O(c^2)`$ 与 $`O(c^{-4/3})`$，不能同时趋零。将区间切成更多块后，两项在同一尺度上仍然相切。

**证明 (0.1)。** 先删去有限块 $`S`$ 中的坏事件，记通过率为 $`\Delta_S`$。对平方自由 $`d`$、$`(d,\prod_{\ell\in S}\ell)=1`$，在保留的素数中计 $`d\mid I_p`$。由 (2.1)，展开
$`\prod_{\ell\mid d}(W_\ell-\ell 1_{e_\ell})`$。每项为一个置换特征乘标量，因各域线性无交，乘积对应子域的合成域 $`F'`$，且

```math
  \sum_{\rm terms}\lvert \text{标量}\rvert [F':\mathbb Q]
   =\prod_{\ell\mid d}((\ell+1)+\ell)\ll_\varepsilon d^{1+\varepsilon}.
```

在 $`F'`$ 的一次素理想上用 $`F'K_S/F'`$ 的 Chebotarev，固定群 $`G_S`$ 只收允许的类。该一次素理想的 Frobenius 限制到 $`K_S`$ 就是原有理素数的类。尖截断误差
$`\ll_{E,\Gamma}[F':\mathbb Q]\sqrt X\log^2(2Xd)`$，由标准 ERH Chebotarev 及 (3.1) 在合成域上应用，剩余次数大于一的素理想至多 $`O([F':\mathbb Q]\sqrt X)`$。$`p\mid d`$ 逐一排除代价也在界内。所以所求计数为

```math
 \Delta_S\operatorname{Li}(X)\prod_{\ell\mid d}\delta_r(\ell)
    +O_{E,\Gamma,\varepsilon}(d^{1+\varepsilon}\sqrt X\log^2(2Xd)). \tag{4.2}
```

**合成域。** 块外平方自由 $`d`$，由 (2.1) 各项的陪集集合为直积，子域亦取合成域 $`F'`$。置 $`L'=F'K_S`$。即使 $`F'`$ 非正规，$`L'/F'`$ 仍 Galois 且群恰为 $`G_S`$。一次素理想的 Frobenius 限制在 $`K_S`$ 给原有理素数的类。共同未分歧处所求计数正是按置换特征相乘后的加权计数。设 $`n'=[F':\mathbb Q]`$，则

```math
[L':\mathbb Q]=n'[K_S:\mathbb Q],\qquad H_{L'}\ll_{E,\Gamma}n'\log(2d),\qquad
\sum \lvert c_{F'}\rvert n'=\prod_{\ell\mid d}(2\ell+1)\ll_\varepsilon d^{1+\varepsilon}.
```

第一式由无交，第二式用包含 $`K_S`$ 的正规合成域作 (3.1) 再降塔。第三式逐层比率是 $`(\ell+1)k/k`$ 与 $`\ell\lvert G\rvert /\lvert G\rvert`$。固定 $`S`$ 的分歧素数还包括 $`S`$ 本身，并非只写 $`d\Delta_E`$ 就能覆盖。若某项域中不分歧而正规闭包中分歧，或 $`p=\ell\mid d`$，应统一删去再补原计数。每个 $`d`$ 仅 $`O_{E,\Gamma}(1+\omega(d))`$ 个有理素数。原计数加总至 $`L`$ 为 $`O(L(1+\log\log(3L)))`$。对已展开的项保守地再乘 $`\prod(2\ell+1)`$ 和对数也在预算内。

**三个固定权的尖截断。** 用平坦的光滑 $`\chi`$，$`\chi=1`$ 于 $`[0,1/8]`$、$`=0`$ 于 $`[1/4,\infty)`$。中部权在开单位区间为 $`1-\chi(v)-\chi(1-v)`$，向外延零。令 $`b(v)=\chi(v)-\chi(2v)`$，支撑于 $`[1/16,1/4]`$。对 $`[x,2x]`$，左端直接用基点 $`x`$、长度 $`2^{-j}x`$、权 $`b`$，右端用基点 $`2x-2^{-j}x`$、同长度、权 $`b(1-v)`$。$`\eta\le1`$，只出现三个固定权。叠加到长度约 1，端点剩余的整数范数共 $`O(1)`$ 个，代价 $`O(n'\log(2x))`$。主项按长度精确相加至 $`O(1)`$，各阶加权误差 $`\ll_{E,\Gamma} n'\sqrt x(\log(2d)+j+1)`$。先求 $`j\le \log_2 x+O(1)`$ 再二分求和，$`\sqrt x`$ 几何衰减。分部求和给未加权的 $`O_{E,\Gamma}(n'\sqrt X\log^2(2Xd))`$。仅对通过的有限块类求和。乘标量后主项为 $`\Delta_S\operatorname{Li}(X)\prod_{\ell\mid d}\delta_r(\ell)`$，误差正是 (4.2)。这一路不另需扣高剩余次数。

置 $`\alpha=(r+4)/(6r+4)`$，$`L=X^\alpha`$，$`T=L^{1/2}`$。对 $`S`$ 外 $`\ell\le T`$ 的失败素数乘积 $`B(p)`$，用 $`\sum_{d\mid B(p),d\le T}\mu(d)`$ 代替 $`1_{B(p)=1}`$。仅当 $`B(p)>T`$ 时可能有误，此时按顺序相乘，首个跨越 $`T`$ 的除数必在 $`(T,T^2]`$。逐点误差不超过 $`1+\tau(N_p)\ll_\varepsilon X^\varepsilon`$。对这些见证和截断主和分别使用 (4.2)。由于 $`\prod_{\ell\mid d}\delta_r(\ell)\ll_\varepsilon d^{-r-1+\varepsilon}`$，主项延拓的尾和见证主项都 $`\ll X^{1+\varepsilon}T^{-r}`$。$`T<\ell\le L`$ 直接用 (3.6)，$`\ell>L`$ 用 (4.1)。全部误差至多

```math
 \ll_\varepsilon X^\varepsilon\left(XT^{-r}+\sqrt X L^2+
             (X/L)^{1+2/r}\right).
```

最后一项若对全区间使用 (4.1) 的第一式则不需要对数分母。$`1/2+2\alpha=(1-\alpha)(1+2/r)=1-\kappa_r`$ 且 $`r\alpha/2>\kappa_r`$。缩小中间的 $`\varepsilon`$ 即证。$`\Box`$

**另一推论。** 当 $`r\ge7`$，$`I_p`$ 在素数上是紧的，即 $`\lim_{A\to\infty}\limsup_X\Pr_{p\le X}(I_p>A)=0`$。大素因子已由 (3.6)、(4.1) 排除。余下固定 $`\ell`$ 上 $`\ell^k\mid I_p`$ 蕴含 $`\det(1-g)\equiv0\bmod\ell^k`$，其极限测度为零，因为 $`\ell`$ 进线性像开，非零多项式零集 Haar 零测（逐坐标用 Fubini）。有限并后即得。故 $`\lvert \Gamma_p\rvert \ge p/f(p)`$ 对任意 $`f\to\infty`$ 在密度一成立。它仍允许每个固定小素数以正比例整除指标。

## 5　Bridge 1E 的临界情形　秩六的正下密度判据

本节只求正下密度。关键是对同一个失败素数保留 $`\ell/p^{1/4}`$，在两个互补的矩之间插值。这样能在幂相切处比较常数。这里 $`R`$ 固定为二次型 $`h(z)=z^tQz`$ 的行列式 $`\det Q`$，不用把双线性型再乘 2 的调节子约定。

**命题 5.1。** 对秩六的非 CM 对，定义

```math
 A_0=\frac1{4\sqrt3},\qquad B_0=\frac{R^{1/6}}{\pi},\qquad
 C(R)=A_0^{2/5}B_0^{3/5}.
 \tag{5.1}
```

若 $`D_\Gamma>C(R)`$，则 $`\liminf_{X\to\infty}\pi_{E,\Gamma}(X)/\pi(X)>0`$。还可在 $`R`$ 中换用同一有理张成空间在无挠商里的饱和格，$`D_\Gamma`$ 仍用原群。事实上两格的指数及有理挠群阶只涉及有限多个素数，外面的 $`\ell`$ 对两格的模 $`\ell`$ 生成判据一致。以下证明还有一个不使用精细分歧界的版本，取 $`A_0=1/2`$。

### 5.1　窗口与远端

令 $`H>1`$ 是**最后选定的固定常数**，$`Xe^{-H}<p\le X`$，$`w_p=\log p/p`$。素数定理给总权 $`H+o(1)`$，任意固定有限层的通过权为相应比例乘 $`H`$ 加 $`o(1)`$。先固定大常数 $`A>1`$，放 $`s=\ell/p^{1/4}`$。对 $`y`$ 大于所有有限例外，用 (3.6)、(4.1) 在每个二分块上求和。若存在 $`\ell>y`$ 失败且 $`s<e^{-A}`$ 或 $`s>e^A`$，则这批素数的总权至多

```math
 O_{E,\Gamma}\!\left((H+1)(y^{-6}+e^{-2A}+e^{-4A/3})\right)+o_{A,H,y}(1). \tag{5.2}
```

在中间带 $`e^{-A}\le s\le e^A`$，每个有失败的 $`p`$ 任选一个见证 $`\ell_p`$，记 $`s_p=\ell_p/p^{1/4}`$，集合为 $`\mathcal B`$。对每一侧都只对这个选择求矩。第一矩允许扩大到所有配对，第二矩不重复计数。

### 5.2　负二次矩

用 (3.3) 的非正规域 $`F=K_\ell^N`$，$`k=\ell^6(\ell-1)`$，$`n=[F:\mathbb Q]=(\ell+1)k`$。此处需要

```math
 \log\lvert D_F\rvert \le n((1+1/(\ell-1))\log\ell+O_E(1)). \tag{5.3}
```

在好素数 $`\ell`$ 上取 $`\mathcal E/\mathbb Z_\ell`$。对每个标准标签 $`a\in\{0,\ldots,\ell-1\}^6`$，纤维 $`\mathcal G_a=[\ell]^{-1}(\sum a_iP_i)`$ 是有限局部自由秩 $`\ell^2`$ 的概形，系 $`[\ell]`$ 沿截面的基变换。$`\ell`$ 在基环中不可逆，平坦性来自阿贝尔概形的乘法同源。真性处理分母。令 $`c_i(a,b)=\lfloor(a_i+b_i)/\ell\rfloor`$，$`[a+b]`$ 表示标准代表，定义

```math
(a,x)+(b,y)=([a+b],x+y-\sum_i c_i(a,b)P_i).
```

这是各开闭分支上的态射，乘 $`\ell`$ 检查其像确在目标纤维。$`c(a,b)+c([a+b],d)=c(b,d)+c(a,[b+d])`$，两端都是总进位，且交换。逆为 $`([-a],-x+\sum_{a_i\ne0}P_i)`$，单位 $`(0,O)`$，$`\ell`$ 倍为 $`(0,[\ell]x-\sum a_iP_i)=0`$。标签投影有限忠实平坦，得到 fppf 正合列

```math
0\longrightarrow\mathcal E[\ell]\longrightarrow\mathcal G
\longrightarrow(\mathbb Z/\ell\mathbb Z)^6\longrightarrow0 .
```

零标签和标准基标签分别给挠点及所选分点，反向任一标签的泛纤维由它们相加得到，分裂域恰为当地 $`K_{\ell,w}`$。按 [Calegari, *Semistable abelian varieties over Q*, Thms 1.1、1.4](https://www.math.uchicago.edu/~fcale/papers/Semistable.pdf#page=1) 所引 Fontaine，$`v_\ell(\mathfrak D_{K_{\ell,w}/\mathbb Q_\ell})<1+1/(\ell-1)`$，规范为 $`v_\ell(\ell)=1`$。若以当地整数赋值书写，需先除以 $`e_w`$。正规域中这正是 $`v_\ell(D_{K_\ell})/[K_\ell:\mathbb Q]`$。

固定坏素数 $`b`$，取一次固定的半稳定化 $`M/\mathbb Q_b`$。$`\ell\ne b`$ 时半稳定惯性在 $`E[\ell]`$ 上为幺幂，所有元素的阶均为 $`\ell`$ 幂，故由 Cauchy 定理其有限像阶为 $`\ell`$ 幂。平移核亦为 $`\ell`$ 群，故 $`e(MK_{\ell,w}/M)`$ 与 $`b`$ 互素。塔公式给 $`v_b(e(K_{\ell,w}/\mathbb Q_b))\le v_b(e(M/\mathbb Q_b))`$。这里不能宣称原域在 $`b`$ 一定驯分歧。由局部不同指数界，$`b`$ 的贡献 $`\ll_E1`$，再降塔至非正规 $`F`$ 得 (5.3)。此证明不依赖点有整仿射坐标。

令 $`T>4A`$ 固定，$`U(t)=(1-\lvert t\rvert /T)_+`$，$`\tau=4\log\ell`$。取 $`u_j=\sin((j+1)\pi/6)`$，$`0\le j\le4`$。定义 $`a_j`$ 为

```math
 1+2\sum_{j=1}^4 a_j\cos(jx)
 =\frac{\lvert \sum_{j=0}^4u_j e^{ijx}\rvert ^2}{\sum_{j=0}^4u_j^2}.
```

各 $`a_j>0`$，且 $`a_1=\cos(\pi/6)=\sqrt3/2`$，由 $`u_{j-1}+u_{j+1}=2\cos(\pi/6)u_j`$ 及两端外项为零可见。置

```math
 f(t)=U(t)+\sum_{j=1}^4 a_j\big(U(t-j\tau)+U(t+j\tau)\big).
```

$`u=(1/2,\sqrt3/2,1,\sqrt3/2,1/2)`$，$`\sum u_i^2=3`$，故

```math
a_j=\frac13\sum_{i=0}^{4-j}u_i u_{i+j},\qquad
(a_1,a_2,a_3,a_4)=\left(\frac{\sqrt3}2,\frac7{12},\frac{\sqrt3}6,\frac1{12}\right).
```

$`\widehat U(\gamma)=T(\sin(\gamma T/2)/(\gamma T/2))^2`$。乘上非负三角多项式即 $`\widehat f`$。所有移位系数为正，$`f\ge0`$。固定 $`T>4A`$，充分大 $`\ell`$ 下 $`f(0)=1`$，$`f(\log p)\ge a_1(1-4A/T)`$。

取 $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$、$`\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)`$，$`\Lambda(s)=D_F^{s/2}\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_F(s)`$，此处 $`D_F`$ 取绝对值，$`n=r_1+2r_2`$。令 $`\Phi(s)=\int_{\mathbb R} f(t)e^{(s-1/2)t}\,dt=\Phi(1-s)`$，记 $`\int_{(b)}^*`$ 表示沿上行竖线积分除以 $`2\pi i`$，$`b>1`$。由 Fourier 反演和绝对收敛，

```math
S_f=\int_{(b)}^*-\frac{\zeta'_F}{\zeta_F}(s)\Phi(s)\,ds
=\sum_{\mathfrak p,m\ge1}\frac{\log N\mathfrak p}{(N\mathfrak p)^{m/2}}f(m\log N\mathfrak p).
```

补上完成因子，记 $`J=\int_{(b)}^*-(\Lambda'/\Lambda)(s)\Phi(s)\,ds`$，$`G=\Gamma_{\mathbb R}^{r_1}\Gamma_{\mathbb C}^{r_2}`$。则
$`J=S_f-\frac12\log D_F\,f(0)-\int_{(b)}^*(G'/G)(s)\Phi(s)\,ds`$。把线移至 $`1-b`$，函数方程使左线上行积分为 $`-J`$。负对数导数在两极点留数 $`+1`$、非平凡零点留数为负重数，故 Cauchy 给

```math
2J=\Phi(0)+\Phi(1)-\sum_\rho\Phi(\rho).
```

可先用光滑偶近似作移线，取非负光滑自卷积逼近恒等核。对固定 $`\ell`$，分段线性核的 Fourier 衰减 $`O_{\ell,T}((1+\lvert \gamma\rvert )^{-2})`$ 足以支配计重零点和。紧支撑下素理想端有限，无穷位在零处有一致 Lipschitz 控制。把 Gamma 积分移到中线。对实 Gamma 因子的位移 $`j=0,1`$，置 $`a=1/4+j/2`$。在 digamma 差的积分中令 $`u=2t`$，两倍的这项积分等于

```math
(\psi(a)-\log\pi)f(0)+2\int_0^\infty\frac{e^{-2at}}{1-e^{-2t}}(f(0)-f(t))\,dt.
```

两种位移的重数分别为 $`r_1+r_2,r_2`$。合并指数项，利用偶性把两极点项折到正半轴，得到

```math
\begin{aligned}
\sum_\rho\widehat f(\gamma)
={}&-2S_f+4\int_0^\infty f(t)\cosh(t/2)\,dt\\
&+ f(0)(\log D_F-n(\gamma_{\rm E}+\log(8\pi))-r_1\pi/2)\\
&+n\int_0^\infty\frac{f(0)-f(t)}{2\sinh(t/2)}\,dt
+r_1\int_0^\infty\frac{f(0)-f(t)}{2\cosh(t/2)}\,dt .
\end{aligned}
```

最后两行亦可由 $`\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)`$ 和 $`\psi(z)-\psi(a)=\int_0^\infty(e^{-at}-e^{-zt})/(1-e^{-t})\,dt`$ 在中心线逐项代入得到。实位用 $`\psi(1/4)=-\gamma_{\rm E}-\pi/2-3\log2`$，复位再加 $`\psi(3/4)=-\gamma_{\rm E}+\pi/2-3\log2`$。与 [Belabas–Friedman, Math. Comp. 84, p.358, §2 (1)](https://www.math.u-bordeaux.fr/~kbelabas/research/residue-mcom2843.pdf#page=2) 的 $`-2,+4,+1`$ 完全一致。若把素理想和写为单倍而保留整份 $`\log D_F`$，会破坏该归一。

$`f`$ 偶、非负、分段线性且紧支撑，$`\widehat f\ge0`$ 因三角核是区间指标的归一化自卷积。充分大 $`\ell`$ 时 $`f(0)=1`$。在 [Weil–Poitou 公式，Belabas–Friedman §2 (1)](https://www.ams.org/mcom/2015-84-291/S0025-5718-2014-02843-3/S0025-5718-2014-02843-3.pdf#page=3) 中，ERH 使每个非平凡零点贡献 $`\widehat f(\gamma)\ge0`$，故

```math
 2\sum_{\mathfrak p,m\ge1}
 \frac{\log N\mathfrak p}{(N\mathfrak p)^{m/2}} f(m\log N\mathfrak p)
 \le \log\lvert D_F\rvert +O_T(n+e^{4\tau/2}). \tag{5.4}
```

这里求和遍历所有素理想与正整数。两个无穷位积分的核为 $`(f(0)-f(t))/(2\sinh(t/2))`$ 和 $`(f(0)-f(t))/(2\cosh(t/2))`$，在零点附近差为 $`O_T(t)`$，远处有指数衰减，每个积分为 $`O_T(1)`$。极点项 $`4\int_0^\infty f(t)\cosh(t/2)\,dt=O_T(\ell^8)`$。$`n\asymp\ell^8`$ 恰能支付第四个平移，这里不把平移次数送到无穷。

对所选见证 $`\lvert \log p-\tau\rvert \le4A`$，有至少 $`k`$ 个一次素理想，保留 $`m=1`$。由 $`w_ps_p^{-2}=\log p/(\ell^2\sqrt p)`$，(5.3)–(5.4) 给

```math
 \sum_{\ell_p=\ell} w_ps_p^{-2}
 \le\frac{n(\log\ell+O_{E,T}(1))}{2a_1(1-4A/T)\,k\ell^2}.
```

$`\ell`$ 介于 $`X^{1/4}e^{-H/4-A}`$ 和 $`X^{1/4}e^A`$ 之间。固定 $`A,T,H`$ 后 $`X\to\infty`$，素数定理给 $`\sum(\log\ell)/\ell=H/4+2A+o(1)`$ 及 $`\sum1/\ell=o(1)`$。所以

```math
 \limsup_{X\to\infty}\sum_{\mathcal B}w_ps_p^{-2}
 \le\frac{H/4+2A}{2a_1(1-4A/T)}. \tag{5.5}
```

**独立的粗版。** 只用非零余向量的稳定域，次数 $`\ell^2-1`$，每个 $`\ell\mid N_p`$ 给至少 $`\ell-1`$ 个一次素理想。正规闭包位于挠点域，$`v_\ell(\lvert \mathrm{GL}_2\rvert )=1`$，由不同理想界得根判别式对数 $`\le2\log\ell+O_E(1)`$。只保留一阶平移，取 $`a_1=1/2`$、其余零，极点项 $`O_T(\ell^2)`$。同算得 (5.5) 右端换成 $`2(H/4+2A)/(1-4A/T)`$。这个版本已足以证明下面的秩六例子。

由 (5.5) 除以 $`H`$，再使固定带宽相对窗口长度趋零，主系数为 $`1/(8a_1)=1/(4\sqrt3)`$。这里每层极点的实际代价为 $`O_T(n/(k\ell^2))=O_T(1/\ell)`$，故固定窗口不用为极点再付主常数。

#### 负矩的最优性

对保持非负素数端、非负 Fourier 端和原域极点预算的核，**$`A_0=1/(4\sqrt3)`$ 已达最优**。先看有限平移。若归一化三角多项式 $`1+2\sum_{j=1}^J a_j\cos jx\ge0`$，Fejér–Riesz 分解为模平方。$`a_1`$ 是长度 $`J+1`$ 向量对近邻矩阵（副对角元 $`1/2`$）的 Rayleigh 商，故 $`\le\cos(\pi/(J+2))`$，等号由正弦向量达到。固定正的第五移位代价 $`\ell^{10}`$，超出 $`n\log\ell\asymp\ell^8\log\ell`$。即使系数随 $`\ell`$ 变，固定宽度下所有 $`j\ge5`$ 的系数和至多 $`O_T(\ell^{-2}\log\ell)`$，不能改善主常数。

该结论不限于三角帐篷。设偶连续 $`f_\ell\ge0`$ 正定，$`f_\ell(0)=1`$，极点积分为 $`O(\ell^8\log\ell)`$。以支撑于 $`[-a,a]`$ 内积分一的非负正定三角核 $`b`$ 卷积，其中 $`0<a<4A`$ 固定。$`v_j=(b*f_\ell)(j\tau)`$ 是正定序列，$`v_0\le1`$，$`v_1`$ 大于等于所需固定窗的最小值。正性和极点预算给 $`\sum_{j\ge5}v_j\ll_a e^{-5\tau/2}\ell^8\log\ell=o(1)`$。其绝对可和 Fourier 级数非负，截至四项后常数项补 $`2\sum_{j\ge5}v_j`$ 仍非负。故 $`v_1\le(\sqrt3/2)(1+o(1))`$。在 §5.2 先使 $`T`$ 大再送 $`X`$ 即逼近这个上限。无穷位中 $`f(0)-f(t)\ge0`$，固定的负常数只有 $`O(n)`$，不会另削掉 $`n\log\ell`$。

**增大域的检验。** 对同一层的 $`m`$ 重陪集直积，次数比变成 $`(\ell+1)^m`$，坏元素通常只给 $`k^m`$ 个固定点。即使拆成若干轨道再相加也恢复同一总次数。若全部因子在同一条见证线上，$`G/N`$ 在 $`G/H`$ 上的纤维积由于 $`N\triangleleft H`$ 分解成 $`k^{m-1}`$ 份 $`G/N`$，极点也乘同一数。用不可约的新表示需重新核算固定点，不能把直积代数当作只有一个极点的域。异素数配对时两条件同时出现才拿到 $`k_1 k_2`$，次数比为 $`(\ell_1+1)(\ell_2+1)`$。更强的是，秩六同一 $`p`$ 有两枚临界指标素因子时，$`\lvert \Gamma_p\rvert \ll_c X^{1/2}`$，(4.1) 已给 $`O_c(X^{2/3}/\log X)`$。配对上界完全可以与正比例的孤立失败共存。纵使免费让 $`J\to\infty`$，正定性也只把 $`A`$ 的理想下限改为 $`1/8`$，无法使 $`C(R)`$ 消失。

### 5.3　正 $`4/3`$ 次矩

$`L_p=\ker(\mathbb Z^6\to\Gamma_p)`$。$`Q^{1/2}L_p`$ 的余体积为 $`\sqrt R\lvert \Gamma_p\rvert`$，至多

```math
 V_p=\sqrt R\,N_p/\ell_p=(1+O(X^{-1/2}e^{H/2}))\sqrt R\,p^{3/4}/s_p.
```

为使换序严格，取 $`0<\rho<1`$，定义

```math
 \Phi_\rho(t)=\frac{\pi^4}{6}\int_\rho^1 u^3 e^{-\pi u t}\,du,\qquad
 c_\rho=\frac{\pi^4}{6}\int_\rho^1(1-u^3)\,du\longrightarrow\frac{\pi^4}{8}.
```

将格缩放为 $`V_p^{-1/6}Q^{1/2}L_p`$，余体积至多一。高斯 Poisson 求和只取对偶零向量，下界为 $`u^{-3}`$。去本格原点，积分得

```math
 c_\rho V_p^{-4/3}\le
 \sum_{0\ne z\in L_p} V_p^{-4/3}\Phi_\rho(h(z)/V_p^{1/3}). \tag{5.6}
```

令 $`v_p=V_p^{1/3}`$。每个求和项至多 $`h(z)^{-4}`$，因为 $`\int_0^\infty u^3e^{-\pi ut}du=6/(\pi t)^4`$。同时该项至多 $`C_\rho v_p^{-4}e^{-\pi\rho h(z)/v_p}`$。

对 (5.6) 乘 $`\log p`$ 后求和换序。存在只依赖 $`A,R`$ 的正数 $`c,C`$，使
$`m_-=c(Xe^{-H})^{1/4}\le v_p\le C X^{1/4}=m_+`$。对每个非零 $`z`$ 使用 $`\sum_{p:z\in L_p}\log p\le h(z)+O_E(1)`$。按 $`h(z)`$ 分三段。

1. $`h<m_-`$，用 $`O_\rho(m_-^{-4})`$ 乘高度求和，得 $`O_{E,\Gamma,\rho}(1)`$，因 $`\#\{h\le u\}=O_\Gamma(1+u^3)`$。
2. $`h>m_+`$，写成 $`h^{-4}(h/v_p)^4 O_\rho(e^{-\pi\rho h/v_p})`$，后两因子 $`\ll_\rho e^{-\pi\rho h/(2m_+)}`$。对 $`h/m_+`$ 作二分求和，仍为 $`O_{E,\Gamma,\rho}(1)`$。
3. 在中段用 $`h^{-4}`$。六维椭球点数为 $`\pi^3 u^3/(6\sqrt R)+O_Q(u^{5/2}+1)`$，由单位立方体覆盖及边界层体积可得。分部求和给

```math
 \sum_{m_-\le h(z)\le m_+}(h(z)+O_E(1))h(z)^{-4}
 =\frac{\pi^3}{2\sqrt R}\log(m_+/m_-)+O_{E,\Gamma}(1)
 =\frac{\pi^3}{8\sqrt R}H+O_{E,\Gamma,A}(1).
```

左边 $`V_p^{-4/3}=(1+o(1))R^{-2/3}p^{-1}s_p^{4/3}`$。于是

```math
 \limsup_{X\to\infty}\sum_{\mathcal B}w_ps_p^{4/3}
 \le \frac{\pi^3 R^{1/6}}{8c_\rho}H+O_{E,\Gamma,A,\rho}(1). \tag{5.7}
```

特别地这里没有对无限多 $`z`$ 直接求发散的 $`h(z)^{-3}`$，也没有把二分窗口中的常数误差重复支付 $`H`$ 次。

### 5.4　合并与量词

$`(-2)(2/5)+(4/3)(3/5)=0`$，故

```math
 \sum_{\mathcal B}w_p\le
  \left(\sum_{\mathcal B}w_ps_p^{-2}\right)^{2/5}
  \left(\sum_{\mathcal B}w_ps_p^{4/3}\right)^{3/5}.
```

给定任意容差 $`\eta>0`$，先选 $`y,A`$ 大使 (5.2) 的系数小，再选 $`T\gg A/\eta`$ 大、$`\rho`$ 小，再取 $`H`$ 充分大以吸收 (5.5)、(5.7) 的常数。对每个这样固定的 $`H`$，最后取 $`X`$ 充分大。由此零散的远端和临界带合计在窗口内至多 $`(C(R)+\eta)H`$ 的权。更精确地，

```math
 \lim_{y\to\infty}\limsup_{H\to\infty}\limsup_{X\to\infty}
 \frac1H\sum_{\substack{Xe^{-H}<p\le X\\ P^+(I_p)>y}} w_p\le C(R). \tag{5.8}
```

有限小筛通过比例至少为 $`D_\Gamma`$。若有严格余量，固定一个足够大的 $`H`$，窗口内成功权至少 $`cH`$，其中 $`c>0`$。因 $`w_p\le e^H\log X/X`$，得到 $`\pi_{E,\Gamma}(X)\ge cH e^{-H}X/\log X`$ 对一切足够大 $`X`$ 成立。这里证明了**自然下密度正**。$`D_\Gamma-C(R)`$ 只是长固定对数窗口中的权余量，不能原样写成自然下密度的数值。沿该充分条件证明完整密度，需要固定窗口的小量或直接控制 (2.5) 的尾。(5.8) 的极限次序本身不能替代自然密度。$`\Box`$

### 5.5　可核实的非 CM 秩六实例

取 [Rubinstein 的秩六记录，最小 naive height 表第 1 行](https://www.math.uwaterloo.ca/~mrubinst/elliptic_curves/records/rank_6.html) 的

```math
 E:\quad y^2+y=x^3-277x+4566,\qquad
 (P_1,\ldots,P_6)=((-21,33),(1,65),(5,57),(19,78),(21,89),(22,95)).
```

取这六个**给定点本身**生成的 $`\Gamma`$。不用外部数据库的秩上界或生成元断言。

**线性像。** $`\Delta=-7647224363`$，其绝对值为素数，$`c_4=13296`$ 与之互素，$`j`$ 非整，故非 CM。仅一处乘法坏约化，$`v_{\lvert \Delta\rvert }(j)=-1`$。$`N_2=5,\ N_3=7`$。用 [Serre 1972，§5.4 Prop. 23，英译 pp.46–48](https://static1.squarespace.com/static/57bf2a6de3df281593b7f57d/t/600db4f1676f6519410f71e9/1611511026377/serre_1972_translation.pdf#page=46)，若某 $`\ell`$ 线性像不满，半稳定与该 $`j`$ 赋值迫使 $`\ell\mid N_p`$ 对所有好 $`p`$ 成立。即使只用 $`p\ne\ell`$，$`2,3`$ 两处已给矛盾。因而所有 $`\ell`$ 线性像全满，也没有非零有理挠点。

**独立性与高度。** 附录 A 用约化群中阶恰含一次 $`\ell`$ 的素数检验六点在 $`E(\mathbb Q)/\ell E(\mathbb Q)`$ 的独立性，覆盖 $`\ell=2,3,5,7,11,13,17,19,23`$。在一个这样的 $`p`$，乘 $`N_p/\ell`$ 给到阶 $`\ell`$ 循环群的同态，选择任一非零像为基即可有一行 $`\mathbb F_\ell`$ 线性测量。六行满秩足够。模 2 独立和无挠排除整数关系。

对任一非零有理点令 $`x=a/b`$ 既约，$`b>0`$，$`M=\max(\lvert a\rvert ,b)`$。记 $`f(x)=4x^3-1108x+18265`$。倍点的分子分母为

```math
 F=(a^2+277b^2)^2-36530ab^3,\qquad
 G=b(4a^3-1108ab^2+18265b^3).
```

二者互素。公共素因子 $`t`$ 不整除 $`b`$，由 $`G`$ 排除 2。若 $`t`$ 为奇素数，$`f(x)=(2y+1)^2\equiv0\bmod t^2`$，而 $`F(x,1)=(3x^2-277)^2-2xf(x)`$ 迫使 $`t\mid f'(x)`$。将三次式平移 $`x`$，常数项被 $`t^2`$ 整除、一次项被 $`t`$ 整除，故 $`t^2\mid\operatorname{disc}(f)=16\Delta`$，矛盾。

有 $`M^4/40\le\max(\lvert F\rvert ,\lvert G\rvert )\le114000 M^4`$。上界逐项取绝对值。下界在 $`x\le0`$ 或 $`0\le x\le1`$ 用 $`F`$，$`1\le x\le20`$ 时 $`f(x)>10000`$（取导数求最小值），$`20\le x\le40`$ 有 $`f(x)>x^3`$，$`x\ge40`$ 有 $`F(x,1)\ge(1-36530/40^3)x^4`$。迭代给

```math
 4^{-j}\!\left(\frac{\log M_j}{2}-\frac{\log40}6\right)
 \le\widehat h(P)\le
 4^{-j}\!\left(\frac{\log M_j}{2}+\frac{\log114000}6\right),\quad M_j=M(2^jP).
```

六个 $`M_2`$ 的二进制长度依次为 $`82,71,74,78,79,79`$，故每点高度 $`<(82\log2+\log(114000)/3)/32<1.90`$。Hadamard 给 $`R^{1/6}<1.90`$。

**饱和性。** 每个非零点 $`\widehat h>1.45`$。$`M\ge65`$ 时由 $`j=0`$ 直接得。$`M\le64`$ 时，分母必为平方（负赋值时比较方程两侧），枚举有 25 个 $`x`$，$`M_3`$ 的二进制长度至少 291，代入下界即可。令 $`i`$ 为 $`\Gamma`$ 在其饱和格中的指数。后者的余体积 $`\sqrt R/i`$。半径 $`\sqrt{1.45}`$ 的六维球不含非零格点，由 Minkowski

```math
 i\le\frac{64\cdot6\sqrt R}{\pi^3(1.45)^3}
 <\frac{64\cdot6(1.90)^3}{\pi^3(1.45)^3}<28 .
```

附录 A 已排除所有可能素因子，故 $`i=1`$。

**结论。** 对奇 $`\ell`$ 用 §2.1 的中心元论证，对 $`\ell=2`$ 用 $`\mathrm{GL}_2(\mathbb F_2)=S_3`$ 的正规 $`C_3`$，其阶与 2 互素且 $`V^{C_3}=0`$，通胀限制给 $`H^1(S_3,V)=0`$。因此每个单层的 Kummer 像也满。无需假定各层独立，由并集界

```math
 D_\Gamma\ge1-\sum_{\ell}\delta_6(\ell)
 >1-2\sum_{n\ge2}n^{-7}\ge47/48.
```

末步用首项加从 2 起的积分。$`C(R)<0.341`$，仅用粗版也 $`<0.561`$。命题 5.1 证明这六点有正自然下密度的同时生成素数。这个结论严格弱于其密度等于 $`D_\Gamma`$。§10 还会在这条曲线上给出固定单点的有限选择结论。

### 5.6　定理 B 的最优径向常数与有理证书

先写清目标。取 $`Q_{ij}=(\widehat h(P_i+P_j)-\widehat h(P_i)-\widehat h(P_j))/2`$，故 $`Q_{ii}=\widehat h(P_i)`$。若两矩每单位窗口上界为 $`A,B`$，把全部质量 $`A^{2/5}B^{3/5}`$ 集中在 $`s=(B/A)^{3/10}`$ 就同时取等。只用这两个矩，最后一步 Hölder 已无改进空间。

给方法划清边界。保持 §5.3 逐 $`z`$ 的上界 $`h(z)+O_E(1)`$、中段的逐点包络 $`h^{-4}`$，允许任意有界紧支撑非负径向核 $`0\le\Phi(t)\le t^{-4}`$，以及有同样尾控制的极限。在所有余体积至多一的六维格上要求统一非零向量和下界。此类的**精确最优常数**为

```math
\begin{aligned}
m_6&=\min_{\operatorname{covol}(M)=1}\ \sum_{0\ne v\in M}\lVert v\rVert ^{-8},\\
A_*&=\frac1{4\sqrt3},\qquad B_*=\frac{\pi^3 R^{1/6}}{8m_6},\qquad
C_*=\left(\frac{\pi^9R^{1/2}}{48\cdot8^3m_6^3}\right)^{1/5}.
\end{aligned}
\tag{A1}
```

这里 $`A_*`$ 的范围如 §5.2，$`C_*`$ 指独立估两矩再作 Hölder 的下确界。没有定义所有可能证明的全局优化问题。

逐点包络立即给任一可行格下界 $`\le m_6`$。反向取连续非增 $`\chi`$, 在 $`[0,1]`$ 为 1、$`[2,\infty)`$ 为 0，$`0\le\chi\le1`$。用 $`\min(j,t^{-4})\chi(t/j)`$。较小余体积格放大到一只会降低和。若最短向量趋零且 $`j\to\infty`$，仅 $`\pm v`$ 就使和发散，故近极小格在 Mahler 紧集内。紧集上对每个固定截断核，和连续。取收敛子列、先以固定截断从下控制再单调去截断，就得到极限 $`m_6`$，并同时证明极小值存在。紧支撑及有界性支付 §5.3 的两个端点，先固定核后送 $`H`$。这说明不能直接在换序后放任发散的无穷调和和，也说明 (A1) 的等号确为此方法的极值。

精确值也可由可终止的双侧逼近定义。取已知上界 16，极小格的最短长度 $`\ge(2/16)^{1/8}>1/2`$。Minkowski 第二定理给六个独立向量，长度均 $`\le B=2^6\,2^5/(\pi^3/6)`$。它们生成的子格指数 $`\le B^6`$。以这六向量为列，真格在其坐标中介于 $`\mathbb Z^6`$ 与 $`i^{-1}\mathbb Z^6`$，枚举有限商的子群即可取回所有可能的超格。连续列矩阵在有界闭盒中且行列式绝对值为整数 $`i\ge1`$。每个指数及子群可用行列式归一化的有理网格逼近，保留 $`\lvert \det\rvert \ge1/2`$ 的邻域，逆矩阵范数有显式上界。对有限部分在小盒用区间运算，并丢弃不含目标行列式的盒。上界可直接用归一化网格格，低端取盒上有限部分的最小下界。半径尾用互不相交半径 $`1/4`$ 球和二分求和为 $`O(T^{-2})`$，网格邻域可由一致逆范数改用更小正半径。先增截断，再细分网格，紧性给任意精度。这是极慢的精确说明，这里的数值区间采用下节更短的代数证书。

#### 双侧有理证书

用 Poisson、实多项式验根和一个具体格的有限枚举可证明以下双侧界。

```math
\boxed{15.016910<m_6<15.293571,\qquad
B_{\rm cert}=\frac{3R^{1/6}}{4\pi\cdot0.92498},\qquad
C_{\rm cert}=A_*^{2/5}B_{\rm cert}^{3/5}.}
\tag{A2}
```

$`B_{\rm cert}\simeq0.258095R^{1/6}`$，$`C_{\rm cert}/C(R)\simeq0.881774`$。这严格加强命题 5.1。基线 $`g=3/4`$ 对只取高斯对偶零项的那一步成立，但有被丢掉的正能量。下面把它取回一部分。

**第一步，拆开能量。** 对余体积一格 $`M`$，置 $`x_v=\pi\lVert v\rVert ^2,y_w=\pi\lVert w\rVert ^2`$，$`w\in M^*`$。将 Mellin 积分 $`\int_0^\infty u^3(\theta_M(u)-1)\,du`$ 在 1 处分开，低段 Poisson 后令 $`t=1/u`$，得到

```math
\frac{6}{\pi^4}\sum_{v\ne0}\lVert v\rVert ^{-8}
=\frac34+\sum_{v\ne0}e^{-x_v}A(x_v)+\sum_{w\ne0}e^{-y_w}D(y_w),
```

```math
A(x)=\frac{x^3+3x^2+6x+6}{x^4},\qquad
D(y)=\int_0^\infty\frac{e^{-yu}}{(1+u)^2}\,du
=\int_0^\infty\frac{t e^{-t}}{y+t}\,dt.
\tag{A3}
```

**重要复核。** 对偶项有 $`t^{-2}`$ 的换元因子，$`D(y)<1/y`$。若把它当成下界，所得证书方向就会反转。以下计算全部用 (A3)。

**第二步，纯有理下界。** 对 $`a=1,2`$，令 $`N_0=0,D_0=1,N_1=1,D_1=x+a+1`$，两序列都按

```math
U_j=(x+2j+a-1)U_{j-1}-(j-1)(j+a-1)U_{j-2}
```

递推，记 $`R_a=N_6/D_6`$。这是权 $`t^ae^{-t}/a!`$ 的六节点 Gauss 求积对 $`(x+t)^{-1}`$ 的值。可直接验证下界。令 $`p_j(t)=(-1)^j j!L_j^{(a)}(t)`$，则 $`(-1)^jp_j(-x)=D_j(x)`$，按 Laguerre 正交性，$`\int (D_j(x)-(-1)^jp_j(t))/(x+t)\,d\mu_a(t)=N_j(x)`$。在 $`j\ge2`$ 代入三项递推，多出的 $`p_{j-1}`$ 积分为零。再利用 $`(p_j(-x)-p_j(t))/(x+t)`$ 次数至多 $`j-1`$，余项正好是 $`\int p_j(t)^2/(x+t)\,d\mu_a(t)/p_j(-x)^2>0`$。所以

```math
R_1(x)\le D(x)\le\frac{1-2R_2(x)}{x},\quad x>0.
```

上界由 $`1-xD(x)=\int t^2 e^{-t}/(x+t)\,dt`$ 得。此处的 $`D_j`$ 只是多项式。

**第三步，构造一个有理多项式证书。** 取 $`P(x)=\sum_{i=0}^{15}c_i L_i^{(2)}(2x)`$，$`Q(x)=\sum_{i=0}^{15}(-1)^ic_i L_i^{(2)}(2x)`$，本段 $`Q`$ 与高度矩阵无关。高斯 Fourier 变换把 $`e^{-x}P(x)`$ 送到 $`e^{-y}Q(y)`$。例如对生成函数 $`(1-z)^{-3}\exp[-x(1+z)/(1-z)]`$ 作变换即把 $`z`$ 换为 $`-z`$。设 $`N,D_6`$ 为 $`a=1`$ 的六阶分子分母，要求

```math
F=x^3+3x^2+6x+6-x^4P,\quad G=N+D_6Q
```

在 $`27/5,119/10,92/5,263/10`$ 四点的值和导数都为零，共 16 条线性方程。精确解唯一。各除以这四点的平方因子之积，所得两个多项式在零处为正、用 Sturm 序列算得正半轴实根数均为零（见附录 A 的 Sturm 步骤）。故 $`P\le A,Q\ge-R_1`$。用 Poisson 移走 $`\sum_{v\ne0}e^{-x_v}P(x_v)`$ 后，(A3) 右边至少为

```math
g=\frac34+Q(0)-P(0)=0.9249800495795\ldots>0.92498.
```

这里的对偶余项是 $`D+Q`$，符号不能倒。借 §5.6 的截断格核就得到 (A2)，无需假设多项式核本身非负。四个有理接触点是构造选择，未宣称它们给所有多项式的最优解。

**第四步，上界。** 取对角 2、边 $`(1,2),(2,3),(3,4),(4,5),(3,6)`$ 上 $`-1`$、余处零的对称矩阵 $`M_0`$，行列式 3。Gram 矩阵 $`3^{-1/6}M_0`$ 余体积一，记 $`b=3^{1/6}`$。按 $`M_0`$ 的偶范数 $`2,4,\dots,28`$ 和 $`3M_0^{-1}`$ 的偶范数 $`2,4,\dots,60`$ 枚举重数，分别为

```text
72 270 720 936 2160 2214 3600 4590 6552 5184 10800 9360 12240 13500
0 54 72 0 432 270 0 918 720 0 2160 936 0 2700 2160
0 5184 2214 0 5616 3600 0 9504 4590 0 9180 6552 0 15120 5184
```

取 $`x=2j\pi/b,\ y=2j\pi b/3`$，以 $`(1-2R_2(y))/y`$ 控制 $`D(y)`$。遗漏项两格都在平方长度 $`>24`$ 处，最短长度均 $`>1`$。在 $`[j,j+1)`$ 平方壳最多 $`(1+2\sqrt{j+1})^6`$ 个点，两尾和 $`\le2\sum_{j\ge24}(1+2\sqrt{j+1})^6 e^{-\pi j}<10^{-13}`$，因为此处 $`A,D<1`$。取 $`3.1415926535<\pi<3.1415926536`$，$`1.200936955<b<1.200936956`$。先用 $`e^{-x}A(x)`$ 与 $`e^{-y}D(y)`$ 递减把自变量减至有理下端点，再在该端点用有理上界，用 $`1/\sum_{k=0}^{190}x^k/k!`$ 上界 $`e^{-x}`$。每项上舍至 $`10^{-16}`$ 后乘重数。有限部分归一和小于 $`0.942021140`$，加尾再乘 $`\pi^4/6`$ 得 (A2) 的上界。这是一个试验格，不假设 $`E_6`$ 使该能量极小。

**含义。** (A1) 的变分等号和 (A2) 的双侧区间给出本方法能做到什么。$`m_6`$ 有限，故对固定正 $`R`$ 即使完全解决这一能量优化，$`C_*`$ 仍严格正。单靠改核或切更多块不能从 (5.8) 得到 (11.1)。基线 §6 的根基下界没有按素数大小分配质量，§7 的有界次数全局点控制不统计变特征分点，§8 的横向类数公式也未给固定曲线的群阶平均。这里缺的是随 $`\ell`$ 变化的算术输入。

用上面的紧支撑截断把 (5.6) 的下界常数逼近 $`m_6`$。上端只需把 $`m_+`$ 乘固定支撑半径，新增对数为常数。于是 (5.8) 右端可依次换成 $`C_*`$ 和较大的 $`C_{\rm cert}`$。只要 $`D_\Gamma>C_*`$ 就能固定窗口。特别地 (A2) 给完全可算的充分条件，收紧幅度为 $`1-(0.75/0.92498)^{3/5}`$，约 11.82%。

## 6　Bridge 1A　分母、截断 Vojta 与光滑部分

### 6.1　实际可得的不等式

写 $`x(mP)=A_m/B_m^2`$，$`c=\widehat h(P)>0`$。将 [Vojta 原文](https://github.com/openai/math) Thm A 用于 $`(E,[O])`$，$`K_E=0`$，$`A=[O]`$，取固定坏素数集和无穷位为 $`S`$。有理点的判别式项为零，曲线的真闭例外集有限，点列不重复。因 $`h_{[O]}(mP)=cm^2+O(1)`$，

```math
 (1-\epsilon)cm^2-O_\epsilon(1)
 \le\sum_{p\notin S,\ p\mid B_m}\log p
 \le\log\operatorname{rad}(B_m)\le\log B_m\le cm^2+O(1). \tag{6.1}
```

这直接证明 $`\log(B_m/\operatorname{rad} B_m)=o(m^2)`$，从而重因子的全部对数质量也是 $`o(m^2)`$。它也限制任意**固定**有限素数集的贡献。移动 $`S`$ 至 $`p\le X`$ 时，没有可用的统一小常数。`thm:det` 的余切电荷在此有理点、一维、好素数、横截相交时仍只记一次，`UnboundedVojta` 的相对分歧项也不因同一有理点换基域而产生一个小素因子惩罚。显式 $`abc`$ 的 $`\mathrm{tow}_6(10^{15}(1+\lceil1/\eta\rceil))`$ 截断使常数有效，仍保留根基下界的方向。

设 $`B_{m,\le X}`$ 为所有 $`p\le X`$ 的幂部乘积。可严格给出

```math
 \log B_{m,\le X}\le\min\{cm^2+O(1),\ \vartheta(X)+o(m^2)\},\quad
 \sum_{m\le M}\#\{X/2<p\le X:p\mid B_m\}\ll M^3/\log X. \tag{6.2}
```

因此 $`X=o(m^2)`$ 时光滑部分的对数确为 $`o(m^2)`$。对全部 $`p\le X`$，还可用 $`\omega(n)!\le n`$ 得 $`O(M^3/\log(2M))`$，并由 $`p\mid B_m\Leftrightarrow d_p=\operatorname{ord}_p(P)\mid m`$ 得精确换序

```math
 \sum_{m\le M}\omega_X(B_m)
 =\sum_{\substack{p\le X\\p\ {\rm good}}}\lfloor M/d_p\rfloor+O_E(M).
```

把 $`d_p`$ 按二分块，用 (4.1) 与 $`\pi(X)`$ 取小，还得 $`O_E(M + M(X/\log(2X))^{2/3})`$，切点为 $`(X/\log(2X))^{1/3}`$。这是有效的总量改进，但不能把临界段中**不同**的坏素数压至小量。下端 $`M\asymp X^{1/3}`$ 已允许正比例，$`M\gg X^{1/3}`$ 则更宽松。

[Stewart–Yu 与 Pastén 的根基估计](https://arxiv.org/abs/2612.02284)控制加法三元组的大小相对根基的上界，[最大素因子型结果](https://arxiv.org/abs/2312.03566)与 [EDS 素因子文献](https://www.cs.uleth.ca/~akbary/Akbary-Yazdani.pdf)也不把出现一个大素因子升级为几乎全部对数质量都在大素因子。Mahler–Siegel 的整点有限性针对固定 $`S`$，出现一个 $`S`$ 外因子即可摆脱该整性条件。这里对 (6.1) 的使用比直接把 $`abc`$ 套在一个坐标等式上更明确。

**多点的真实增益。** 若 $`P,Q`$ 独立，则
$`\log\gcd(B_m(P),B_m(Q))=o(m^2)`$。在 $`E^2`$ 的原点吹起，例外除子 $`D'`$ 即典范类。以空边界用 Thm A，取两个因子的乘积极化之拉回为大线丛，$`h_{D'}`$ 控制各个有限位上理想 $`(t_1,t_2)`$ 的共同接触阶，下界为有限好素数处的对数 gcd 减 $`O(1)`$（其余局部 Weil 函数有下界）。固定坏素数处用形式群，固定点倍数的分母赋值为 $`O(1+\log m)`$，由进入形式群的固定倍数和足够深层形式对数得到。真闭例外集投影后由 Mordell–Lang 与 $`\operatorname{End}_{\overline{\mathbb Q}}E=\mathbb Z`$ 只含有限多个 $`(mP,mQ)`$，因为任何无限交给出一个非平凡整系数挠关系。参见 [椭圆 BCZ 的有效版本](https://hexagonmath.org/pdf/2612.01095v1)。因此两点同时归零的对应和在二分素数块是 $`o(M^3/\log X)`$。对于一个点，两个倍数的 gcd 已由 $`\gcd(m,n)`$ 控制。对于高秩，$`m=N_p/\ell`$ 的上限在缺口内远超过 $`X^{1/3}`$，此定性增益不胜 (4.1)。若改在短关系盒 $`\lVert z\rVert \le U`$ 上对两条关系作 gcd，逐对 $`o(U^2)`$ 即使一致也面对 $`O(U^{2r})`$ 对，原单关系预算仅 $`O(U^{r+2})`$。需要额外的交叠估计。

### 6.2　Type A 的准确对象

若 $`cm^2>\vartheta(X)+O(1)`$，平方自由且 $`X`$ 光滑的 $`\widetilde B_m\asymp e^{cm^2}`$ 不存在，不能把这种模型无条件延伸到全部 $`m`$。在临界段 $`m\asymp X^{1/3}`$ 完全可以。对单个 $`m`$，取 $`[X/2,5X/8]`$ 与 $`[7X/8,X]`$ 的素数各一池。取整数 $`k`$ 使 $`k\log(5X/8)<cm^2<k\log(7X/8)`$，可选区间长度 $`\asymp m^2/\log^2X\to\infty`$。先取 $`k`$ 个小池素数，再逐一换成大池素数，每次增量不超过 $`\log2`$，第一次越过即得。每个数有 $`\asymp m^2/\log X`$ 枚不同素因子。对一小段 $`\asymp X^{1/3}`$ 个 $`m`$ 可选不相交的池内元素，只要段长前的常数足够小。下文 §8.2 加上整除结构、Hasse 界和素商。反例只排除从根基与高度等数值不等式推所需上界的步骤，不排除对真正 EDS 递推的进一步利用。

## 7　Bridges 1B 与 1C　几何点和素数装填

### 7.1　1B　固定对象与正特征纤维

固定 $`E,P`$ 后 $`[\ell]^{-1}P`$ 是次数 $`\ell^2`$ 的零维有限 étale 概形。若把 $`E`$ 或 $`P`$ 放入模空间，必须说明参数、覆盖与投影，符号 $`X_P(\ell)`$ 本身不能把原来的纤维变成一条具有许多有理点的固定高亏格曲线。即使 $`\ell`$ 固定，模 $`p`$ 的分点也只要求 Frobenius 在几何纤维上有不动点。$`g=I`$ 分支还须使用 (2.2)，单点可能失败却在 $`E_p`$ 中没有有理 $`\ell`$ 分点。

**Type A，局部点推出全局有界次数分点。** 取 (2.1) 的任一大 $`\ell`$。仿射群传递作用于单个分点纤维，故每个分点的数域次数恰为 $`\ell^2`$。对任一预给次数上界 $`b`$，令 $`\ell^2>b`$，此纤维无次数 $`\le b`$ 的点。但取 $`g=\operatorname{diag}(a,1)`$，$`a\ne0,1`$，所有 $`v_i=0`$，该共轭类有正密度的素数，模 $`p`$ 全部分点条件同时可解且 $`\ell\mid I_p`$。甚至可以任意指定一个**相容**的有限小层通过类再用 (2.1)。这是原曲线上真实的反例，否定该局部到整体的蕴含。没有证明移动 $`\ell`$ 的坏集有正密度。

强 Bombieri–Lang 的开集与 CHM 的固定属、固定数域上界针对特征零点。Zilber–Pink 的 `thm:main`、`thm:list` 控制固定混合 Shimura 嵌入中子簇的最优子簇次数与列表。[原文](https://github.com/openai/math) 的对象不包括对每个 $`p`$ 单独成立的特化同余计数。Mumford–Tate、复与 $`p`$ 进 Schanuel、Leopoldt、Gross–Kuz'min、曲线周期子空间定理也没有给出这些纤维的跨素数分布估计。把局部解提升到 $`\mathbb Q_p`$ 仍无统一的全局次数界。

### 7.2　1C　把原引理中的常数写全

以下沿用 ERH 原文的标签，用 $`M=q^u`$ 表示其数位重数，避免与 $`m=N_p/\ell`$ 混淆。由 `a:regular`、`a:placeweight`、`a:excess`（L1619–1702），先固定正规 $`K/\mathbb Q`$、$`d=[K:\mathbb Q]`$、$`h\in G`$、在 $`K`$ 完全分裂且有主素理想的充分大固定素数 $`q`$。取 $`a=1/2-\delta`$，$`0<\delta<10^{-3}`$，$`\xi=\delta/1000`$，$`M\asymp X^a`$。所需前提是对每一个 $`s\in\mathcal H`$ 都有

```math
 \sum_{\substack{p\in\mathcal S\\ sp/X\in L^\circ}}
 \frac{p-1}{p^2}\log p
 \,\frac{1_{\operatorname{Frob}_p\in\mathcal C}}{\lvert \mathcal C\rvert }
 \ge \frac{\log q}{d}+M^{-1+\xi},\qquad \mathcal C=[h^{-1}]. \tag{7.1}
```

$`L`$ 在对数坐标长 $`\log q`$，$`L^\circ`$ 是有内距的核，$`L,\mathcal H\subset[M^{-\xi},M^\xi]`$，$`\mathcal H`$ 有 $`\asymp\log M`$ 个长度和间隙有上下界的对数区间。这里是一整个共轭类中**指定元素**的局部次数权。用全部素数替代子集只会增大左端。`r:input`（L2362–2392）给整张量的非负有限位节省之和至多为无穷位宽度，`r:bound`、`r:construction`（L2977–3003）使 (7.1) 不能沿这样的无穷序列成立，因为它会同时给 $`e(T)\le o(1)`$ 和
$`e(T)\ge(\Delta_{\rm ang}\log q/100)\lfloor\sqrt{\log M}\rfloor-o(\sqrt{\log M})`$，其中 $`\Delta_{\rm ang}=(3/\sqrt{10}-2/\sqrt5)/2>0`$。

**次数账目与量词。**

- 对 $`K_\ell`$，$`d=A_\ell\ell^{2r}`$，单数位平均对数宽度 $`(\log q)/d`$，平衡代表元的宽度 $`j(\log q)/d+O_K(1)`$（L2130–2166）。这里的常数含单位格基本域、整基舍入，不能简化成只依赖 $`d`$ 的绝对常数。乘 $`M`$ 后主项和宽度的首项抵消，净盈余为 $`M^\xi`$，未得到乘 $`d`$ 的增益。
- 装配预算 $`\le nM^{2+12\xi}`$（L7230–7232），低传感器的无穷位贡献 **上界** $`U\le nM^{2+60\xi}`$（L6312–6340），$`n`$ 是输出数。取余量 $`b=M^\xi/2`$，L6451–6478 第一阶段的每输出代价为

```math
 \ll\frac{M^\xi}{Xb}\left(M^{2+60\xi}+e^{-b/2}XM^\xi\log M\right)
 \ll X^{-2\delta+30\xi-60\delta\xi}+o(1).
```

这是固定数据下的上界，不能写成 $`U\sim nM^2`$ 的双侧渐近。高数位修正的关键量还包括 $`r_0=\lfloor M^\xi\rfloor`$、$`\eta=r_0\log q/d`$，需 $`M\eta`$ 压过 $`O(M\log^3 M)\operatorname{polylog}M`$（L10612、10791–10836）。代入 $`d\asymp\ell^{4+2r}`$ 即见 $`M^\xi\log q/\ell^{4+2r}`$ 的损失。
- `r:construction` 只保证可在选带以前定下 $`q`$ 阈值。L10488 有 $`q\ge1000`$ 的局部选择，没有给最小适用 $`q=q(d)`$ 或统一 $`X_0(d)`$。完全分裂的**算术代价**可另算。对固定 $`K`$，Hilbert 类域 $`H_K`$ 在 $`\mathbb Q`$ 上正规（由唯一性），次数 $`dh_K`$，绝对判别式 $`\lvert D_K\rvert ^{h_K}`$。在其中完全分裂保证主性。由 `cor:short` 取 $`h=x`$，对给定最低要求 $`q_*`$，可在 $`q\ll 1+q_*+(\log2+h_K\log \lvert D_K\rvert )^2`$ 找到这样的 $`q`$。此界只用于寻找合格素数，张量定理仍要求固定数据。

**直接移植的硬矛盾。** 即使破例准许 $`q`$ 随 $`X`$ 变，带宽已强制 $`\log q\le 2\xi\log M`$。而 $`q`$ 在 $`K_\ell`$ 全分裂时，除固定坏素数外 $`E(\mathbb F_q)`$ 含 $`E[\ell]`$，故 $`q\ge(\ell-1)^2`$，且 $`q\equiv1\bmod\ell`$。因此 $`\ell\le 1+M^\xi\ll X^{a\xi}`$，$`a\xi<5\cdot10^{-7}`$。在 $`\ell=X^{1/4+o(1)}`$ 已经不相容。若把整段素数 $`\ell\asymp L`$ 取合成域，甚至 $`q\equiv1\bmod\prod\ell`$，$`\log q\gg L`$。在独立区 $`\log d_{\rm comp}=(4+2r)\sum\log\ell+O_r(\sum1/\ell)`$。这些是不涉及隐常数的否定证据。非正规商直线域也不能直接代替 (7.1) 的正规域。

**固定标签能否检测并集。** 对任何固定正规测试域 $`K_0`$，在充分大的 $`\ell`$ 上，(2.1) 的交域证明也适用于 $`K_0`$。同一个测试类上可分别取 (2.2) 的失败元和 $`g=-I`$ 的成功元，都由 Chebotarev 实现。这里的成功只指该 $`\ell`$。在直积概率空间中将所有固定坐标保持 Haar 分布，另取一个随 $`X`$ 逃到无穷的坐标强制失败。每组固定边缘最终完全相同，而移动并集概率为 1。故固定类统计不能推出移动尾小。即便假想有逐类统一的 (7.1) 且能在同一伸缩处求和，去标准化后的误差刻度仍是 $`\lvert C_\ell\rvert M^{-1+\xi}`$，对整段求和为 $`L^{r+4}M^{-1+\xi}/\log L`$ 量级。实际上一批下确界还不能直接控制和的下确界。`a:oneinterval` 的 L1584–1608 也明确为固定 $`K`$。结论为原参数直接代入的 Type A 与固定边缘推理的 Type A，允许新张量证书的更广问题保持 Type B。

## 8　Bridge 1D　群阶与分母耦合

### 8.1　先去掉点

[Deuring 的类数公式，参见 David–Smith](https://mypage.concordia.ca/mathstat/cdavid/PAPERS/David%2C%20Smith%20-%20Compositio%202013.pdf#page=6) 在通常的普通迹情形给

```math
 \sum_{\substack{[E']/\mathbb F_p\\ a_p(E')=t}}\frac1{\lvert \operatorname{Aut}_{\mathbb F_p}E'\rvert }
 =\sum_{\substack{f^2\mid t^2-4p\\ D=(t^2-4p)/f^2\ {\text{为序判别式}}}}\frac{h(D)}{w(D)}
```

（右侧采用单位群全阶 $`w(D)`$ 的归一化）。这是横向遍历同构类的质量。一个普通迹类可有许多曲线。对每个 $`p`$ 固定同一有理模型的约化，不能用这组质量除以总质量当成上界。即使固定同一循环群和同一迹，生成元与其 $`\ell`$ 倍在所有迹统计下相同，指标分别为 1 与 $`\ell`$。这是丢失点信息的 Type A。

[David–Wu, Thm 3.9(i)](https://arxiv.org/pdf/0812.2860#page=9) 对适当平方自由 $`d`$ 给群阶整除的 $`d^{3/2}X^\theta\log(dX)`$ 误差，取 $`\theta=1/2`$。本题在素层还可直接改进。对所有非零余向量的置换特征除以 $`\ell-1`$，得 $`1_{\ell\mid N_p}+\ell\,1_{g=I}`$，同 (3.4) 用次数 $`\ell^2-1`$ 的域与挠点域，得

```math
 \#\{p\le X:\ell\mid N_p\}=b_\ell\operatorname{Li}(X)
       +O_E(\ell\sqrt X\log(2X\ell)+1). \tag{8.1}
```

$`p=\ell`$ 可用 $`+1`$。因而在 $`0<a<b<1/4`$，

```math
 \sum_{X^a<\ell\le X^b}\#\{p\le X:\ell\mid N_p\}
       =(\log(b/a)+o(1))\operatorname{Li}(X).
```

由于 $`\ell`$ 为素数，$`\sum 1/\ell`$ 的 Mertens 主项为 $`\log\log L_2-\log\log L_1`$。$`\log(L_2/L_1)`$ 适用于遍历全体整数的调和和。对固定幂窗这是常数，只有尺度比在对数上趋于无穷时才发散。对于本题横跨 $`1/4`$ 的窗，不能把此渐近式外插为定理。无条件的计数上界为 $`\pi(X)\log(2X)/\log L_1`$，因为各 $`\ell`$ 互异且乘积整除 $`N_p`$。若能在该窗平均得到 $`\ll X/(\ell\log X)`$，将给固定幂窗 $`O(\pi(X)\log(b/a))`$，而在秩六的对数窄窗给 $`o(\pi(X))`$。普通 Brun–Titchmarsh 要求一个对 $`p`$ 预定的同余类，$`p\equiv a_p-1\bmod\ell`$ 中的 $`a_p`$ 却由 $`p`$ 决定。逐迹相加损失最多 $`\min(\ell,O(\sqrt X))`$ 个类。这里不能照抄 CM 惰性素数的计算。

### 8.2　放回点，逐 $`m`$ 检验

若 $`\ell\mid I_p`$，$`m=N_p/\ell`$，则 $`\lvert \Gamma_p\rvert \mid m`$，故 $`p\mid B_m(P_i)`$ 对所有 $`i`$ 成立。秩一时反向也成立，只要 $`m`$ 是这个确切的商。高秩反向一般失败，例如 $`E_p=(\mathbb Z/\ell)^2`$，两个基向量都被 $`m=\ell`$ 杀死，指标仍是 1。若 $`\ell>\sqrt{N_p}`$ 且 $`\ell\mid N_p`$ 则 $`\ell`$ 只出现一次，此时反向对任意秩成立。

固定 $`m`$、$`X/2<p\le X`$、$`\ell\in[L_1,L_2]`$ 时，素数还必须落在
$`[mL_1-1-2\sqrt X,mL_2-1+2\sqrt X]`$。对单点可用三项上界的最小值，即

```math
 \frac{cm^2+O(1)}{\log(X/2)},\quad
 O\!\left(\frac{\sqrt X}{\log X}\left(\pi(2X/m)-\pi(X/(3m))\right)\right),
 \quad \pi(X)-\pi(X/2). \tag{8.2}
```

第二项对每个候选素商用长 $`4\sqrt X`$ 区间的素数上界。当 $`m\asymp X^\nu`$、$`0<\nu<1`$，其幂为 $`3/2-\nu`$，与第一项 $`2\nu`$ 在 $`\nu=1/2`$ 相遇。$`\nu<1/2`$ 时它没有改善第一项，$`\nu=1/2`$ 有对数改进但加总远大于目标。$`\nu>1/2`$ 时各候选区间较稀，然而按 $`m\asymp M`$ 求和的这个上界仍达 $`X^{3/2}/\log^2X`$ 量级。若 $`Y`$ 为已知素数下限，可将第一项分母改为 $`\log Y`$。$`p\mid B_m`$ 给出一个候选素因子集合，不会唯一决定 $`p`$。若 $`p`$ 已定，实际迹才给唯一商。

**保留强整除的反例。** 仅凭 (6.1)、Hasse 与素商不能把临界上界降成小量。 下列是一条无穷整数序列，甚至能把对数误差控制到 $`O(1)`$。它只模拟指定数值条件。

取大二幂 $`R`$，对 $`R\le d<2R`$ 令 $`X=R^3/64`$。不同块的 $`[X/2,X]`$ 互不相交。对每个 $`d`$，除了 $`o(X/\log X)`$ 个整数 $`p`$ 外，

```math
 t=(p+1)/d,\quad h=\sqrt X/(20d),\qquad (t,t+h]\ \text{含素数 }\ell .
```

事实上 $`t\asymp Y=X/d`$，$`h\to\infty`$。若此区间无素数，则对每个 $`v\in[t,t+1]`$，$`(v,(1+\delta)v]`$ 也无素数，其中 $`\delta=1/(100\sqrt X)`$。由 [Cully-Hugill–Dudek, Thm 1](https://arxiv.org/pdf/2206.00433#page=2) 的 Selberg 积分 $`\int_1^{3Y}\lvert \vartheta((1+\delta)v)-\vartheta(v)-\delta v\rvert ^2dv\ll\delta Y^2\log^2Y`$，这类 $`v\asymp Y`$ 的测度 $`\ll\delta^{-1}\log^2Y`$。区间重叠次数至多 $`d+1`$，所以坏整数数目 $`O(X^{5/6}\log^2 X)`$，一致足够。还可删去 $`p\equiv-1\bmod d`$ 以排除零迹。

在两个素数池 $`[X/2,5X/8]`$ 和 $`[7X/8,X]`$ 顺序选取互不重复、对各自 $`d`$ 合格的素数，组成平方自由 $`C_d`$。令 $`\widetilde B_n=\prod_{d\mid n}C_d`$。取固定充分小的 $`c_*>0`$，目标
$`\log\widetilde B_n=c_*n^2+O(1)`$。具体地，令 $`C_d=1`$ 于有限初段，此后依次为每个 $`d`$ 拟合

```math
 L_d=c_*d^2-\sum_{e\mid d,\ e<d}\log C_e .
```

若以前各 $`\log\widetilde B_e-c_*e^2`$ 有界，Möbius 反演给 $`L_d=c_* J_2(d)+O(\tau(d))`$，$`J_2(d)=d^2\prod_{s\mid d,\ s\ {\rm prime}}(1-s^{-2})`$。初始段的误差依赖其长度，下面直接控制。

取初始二幂 $`R_0`$ 足够大，$`d<R_0`$ 全置 1。初段误差对 $`L_d`$ 的影响至多 $`c_*\sum_{e\mid d,e<d}e^2`$，若粗略直接减去此项会过大。更准确地，反演中初段以 $`\mu(d/e)`$ 加权，缺失的负项有利。只有 $`\mu(d/e)=+1`$、$`d/e>1`$ 的项会减小 $`L_d`$，这时 $`d/e\ge6`$。因此 $`L_d\ge c_*d^2(1/\zeta(2)-\sum_{k\ge6}k^{-2})-O(\tau(d))`$，上界 $`2c_*d^2+O(\tau(d))`$。用 §6.2 两池替换法（将 $`cm^2`$ 换成 $`L_d`$），使每步新误差 $`\le\log 2`$。每块两池使用总量 $`O(c_*R^3/\log X)`$，预先取 $`c_*`$ 足够小使其分别不超过池容量的四分之一，删去不合格素数后仍有余。这一归纳从 $`R_0`$ 起成立。

于是 $`\gcd(\widetilde B_i,\widetilde B_j)=\widetilde B_{\gcd(i,j)}`$，$`\operatorname{rad}\widetilde B_n=\widetilde B_n`$，在本块 $`n<2R`$ 时所有素因子 $`\le X`$。每个新 $`p\mid C_d`$ 配以循环群 $`\mathbb Z/(d\ell)`$ 及点 $`\ell\bmod d\ell`$，其阶 $`d`$，指标为素数 $`\ell`$，虚拟迹 $`p+1-d\ell`$ 满足 Hasse，且 $`p\mid\widetilde B_m`$ 当且仅当 $`d\mid m`$。这里 $`d\asymp X^{1/3}`$，$`\ell\asymp X^{2/3}`$ 且 $`\ell<X^{2/3}`$。该块有 $`\gg R^3/\log X`$ 个不同坏素数。故连**强整除、近精确二次高度、平方自由、真实有理素数、Hasse 区间及素商**都允许临界预算饱和。它不含固定 $`E`$ 的 Frobenius、点加法递推或真实 EDS 的高次赋值律。对这些额外约束保留 Type B。

## 9　Bridge 1E 续　模数平均、端点反模型与改进指标

### 9.1　平均要达到什么强度

令 $`R_\ell(X)`$ 表示二分块上 $`\ell\mid I_p`$ 的计数减去 (2.3) 主项，避开有限例外。可以用固定非负光滑权及相应积分代替锐截断。对 $`\ell\in(L,2L]`$，单点界给 $`O_\varepsilon(X^{1+\varepsilon}L^3)`$ 的平方和。若另有

```math
 \sum_{\ell\asymp L}\lvert R_\ell(X)\rvert ^2\ll_\varepsilon X^{1+\varepsilon}L^{3-\sigma},
 \tag{9.1}
```

Cauchy 后费用为 $`X^{1/2+\varepsilon}L^{2-\sigma/2}`$。因此直到高度端点 $`L=X^{2/(r+2)}`$ 需要 $`\sigma>(6-r)/2`$ 才有幂余量。若直接对一阶总误差求和，所需 $`L`$ 幂节省为 $`\sigma/2`$。下表为严格幂节省的边界。等号另需处理对数和过渡窗。

| 秩 | 在高度端点直接相加超出 $`X`$ 的幂 | 在 $`X^{1/4}`$ 用高度超出 $`X`$ 的幂 | 对一阶 $`L^2`$ 费用需省的 $`L`$ 次幂 | (9.1) 的 $`\sigma`$ 边界 |
|---:|---:|---:|---:|---:|
| 1 | 5/6 | 5/4 | 5/4 | 5/2 |
| 2 | 1/2 | 1/2 | 1 | 2 |
| 3 | 3/10 | 1/4 | 3/4 | 3/2 |
| 4 | 1/6 | 1/8 | 1/2 | 1 |
| 5 | 1/14 | 1/20 | 1/4 | 1/2 |
| 6 | 0 | 0 | 0 | 0 |

推导为 $`1/2+4/(r+2)-1`$、$`3(r+2)/(4r)-1`$、$`2-(r+2)/4`$。若允许两头自选切点，平衡点 $`(r+4)/(6r+4)`$ 仍留 $`X^{(6-r)/(6r+4)}`$ 的超支比例（$`r<6`$）。只用这两条非负总量约束作区间细分、非负加权或线性规划，单个内点 $`\beta\in(1/4,2/(r+2))`$ 集中质量 $`\asymp X/\log X`$ 就能通过两边，因 $`1/2+2\beta>1`$、$`(1-\beta)(1+2/r)>1`$。这是对这两条**汇总预算**的可行解，未模拟全部 Frobenius 数据。

**三个具体移植检查。**

1. [Newton–Thorne, Symmetric power functoriality II](https://arxiv.org/abs/2009.07180) 给对称幂的自守性。即使把所有 $`\operatorname{Sym}^j`$ 的迹精确给出，同一个 $`g=\operatorname{diag}(1,a)`$、$`a\ne1`$，取全零平移或令 $`v_1=(1,0)`$，所有线性迹相同，(2.2) 的答案相反。对称幂的解析性质也不能从有限阶 Hecke ERH 直接推出平方根误差。这个反例针对遗忘平移后的恢复。
2. [Kowalski 的一般大筛](https://arxiv.org/abs/math/0610021)、[Zywina 的 Galois 大筛](https://arxiv.org/abs/0812.2222) 要控制相关矩阵。即使把两个坐标都写成 (3.3)，独立域的二阶交叉计数也只有 $`O((\ell\ell')\sqrt X\log^2 X)`$ 的直接余项，$`\ell,\ell'\asymp L`$ 时逐行绝对求和可达 $`O(\sqrt X L^3\log^2X)`$。中心化不改变这个上界。若再把指标按标准差 $`\asymp\ell^{-(r+1)/2}`$ 归一，两列费用还乘 $`L^{r+1}`$。没有从这里得到 (9.1)。[Fouvry–Kowalski–Michel–Sawin 的双线性迹函数工作](https://arxiv.org/abs/2511.09459) 在有限域变量上需要相应的层及几何单值群假设。固定有理曲线跨变化的 $`p`$ 之 Kummer Frobenius 没有在此被实现为一个固定有限域上的这种双线性迹函数。
3. [Murty–Naik 式 (2)、(3)、Thm 1](https://arxiv.org/pdf/2608.21573#page=3) 使用 $`\mathbb Q(\zeta_q,2^{1/q})`$、$`i_p=[\mathbb F_p^\times:\langle2\rangle]`$ 以及 $`i_p\le\sqrt X\log X`$ 的截断。其假设控制 $`\sum_{q\le Q}\sum_{c,d\in\mathbb F_q^\times}\lvert \sum'_p e((pd-i_pc)/q)\rvert ^2\ll(Q^3+X)\pi(X)`$，推得整数 2 作原根有 $`\gg X/\log^2X`$ 个素数。该假设并非他们的无条件结论。把 $`p-1`$ 换成 $`p+1-a_p`$ 仍须输入未知 $`I_p`$ 以及所需的相关估计。经典 Bombieri–Vinogradov 对 $`p\bmod d`$ 取最大值时，一个 $`d`$ 仍只能选定一个剩余类，不能对每个 $`p`$ 另选。有限阶 Hecke 估计不会自动制造这个平均。

### 9.2　带 Hasse 界与小模平方根统计的数值反模型

本段加强“误差相加过大”这个说法。对于每个 $`1\le r\le6`$，在任意充分大的素数块 $`(X,2X]`$ 构造循环群阶 $`N'_p`$ 与指标 $`I'_p\mid N'_p`$，满足

- $`\lvert N'_p-p-1\rvert \le\sqrt X`$，$`N'_p/I'_p\gg X^{r/(r+2)}`$，故满足 (4.1) 类型的计数界。
- 对每个平方自由 $`d\le X^{1/4}`$，$`d\mid N'_p`$ 与 $`d\mid I'_p`$ 的比例分别为 $`\prod_{s\mid d}b_s`$ 与 $`\prod_{s\mid d}\delta_r(s)`$ 加 $`O(X^{-1/2}\log^{O(1)}X)`$。这里模拟各素层全像独立的两个标量统计。
- 正比例的 $`p`$ 有 $`I'_p`$ **恰为** $`[2X^{1/4},3X^{1/4}]`$ 中的素数，因此通过整个小筛。

**构造。** 置 $`U=X^{1/4},Y=\lfloor\sqrt X\rfloor`$，每个 $`p`$ 独立均匀选一枚 $`q'\in[2U,3U]`$ 的素数。令

```math
 c_s=\frac{s b_s-1}{1-b_s}>0,\qquad
 c_e=\prod_{s\mid e}c_s\quad(e\text{ 平方自由且素因子}\le U),\qquad
 A_*=\prod_{s\le U}(1+c_s/s),\qquad
 W_*(n)=\sum_{e\mid n,\ e\le Y}c_e ,
```

其中 $`s`$ 一律为素数，$`c_1=1`$，其余未定义的 $`c_e`$ 置零。由 $`c_s=1/s+O(s^{-2})`$，$`\sum_e c_e\ll\log X`$。对 $`d\le U`$ 平方自由，

```math
 \sum_{e\le Y}\frac{c_e}{[d,e]}=A_*\prod_{s\mid d}b_s+O((\log X)/Y),
```

因为 $`[d,e]`$ 表示最小公倍数，每个指定局部因子是 $`(1+c_s)/(s+c_s)=b_s`$。

令 $`J_p=[p+1,p+Y]`$ 为整数区间。第一分支按**未归一化概率** $`q'W_*(m)/(2A_*Y)`$ 给每个 $`q'm\in J_p`$ 分配 $`N'_p=q'm`$。总概率 $`t_{p,q'}=1/2+O(\log X/U)`$，由除数展开及整点误差即得。剩余质量 $`1-t_{p,q'}`$ 在 $`J_p`$ 上按 $`W_*(n)`$ 归一分配。第二分支条件下 $`d\mid N'_p`$ 的概率逐 $`p`$ 已为所求主项加 $`O(\log X/Y)`$。

第一分支需在真素数 $`p`$ 上平均。固定 $`q',k=[d,e]`$，$`Q'=q'k`$，考察模 $`Q'`$ 周期函数

```math
 V_k(p)=\frac{q'}Y\#\{n\in J_p:Q'\mid n\}.
```

在单位剩余类上的均值为 $`1/k+O(q'\tau(Q')/(Y\varphi(Q')))=1/k+O(1/Y)`$，因为要数 $`1\le j\le Y`$ 中 $`(j,Q')=1`$ 者，且 $`q'\nmid k`$，$`\tau(k)/\varphi(k)`$ 有绝对上界。非主 Dirichlet 特征系数的绝对值和为 $`O(1)`$。若 $`Q'\le Y`$，用 $`V_k-1/k=O(q'/Y)`$、Parseval 与 Cauchy 得 $`O(\sqrt{Q'}q'/Y)`$。若 $`Q'>Y`$，至多 $`Y`$ 个类非零，值为 $`q'/Y`$，同法得到 $`O(q'/\sqrt Y)`$。两者都一致有界。$`Q'\ll X`$，删去 $`p\mid Q'`$ 的影响可忽略。Dirichlet ERH 下非主特征的素数和 $`\ll\sqrt X\log^2(2XQ')`$，故对 $`p`$ 平均的 $`V_k`$ 为 $`1/k+O(X^{-1/2}\log^3 X)`$。乘 $`c_e`$ 求和给第一分支所需的**半份**主项。$`d=1`$ 也控制其平均总质量。合并第二分支得群阶统计。

接着对 $`s\le U,\ s\mid N'_p`$ 独立以 $`\delta_r(s)/b_s`$ 标记，$`J`$ 为标记者乘积。于是 $`d\mid J`$ 的统计符合要求。先在第一分支且 $`J=1`$ 时设 $`I'_p=q'`$，其余设 $`I'_p=J`$。第一分支中 $`J=1`$ 以正概率出现。事实上 $`\delta_r(s)/b_s<1,\ \delta_r(s)/b_s=O_r(s^{-r})`$，条件于第一分支，$`s\mid N'_p`$ 的平均概率 $`\ll 1/s`$ 由上段已得，故 $`-\sum_{s\mid N'_p,s\le U}\log(1-\delta_r(s)/b_s)`$ 的均值有界，Jensen 给出正下界。

为确保高度界，若 $`J>X^{2/(r+2)}`$ 则把该指标重置为 1。验证此改动够小如下。对任意仅由 $`s\le U`$ 组成的平方自由 $`d`$，即使 $`d>U`$，有

```math
 \Pr(d\mid N'_p)\ll d^{-1}\prod_{s\mid d}(1+c_s).
```

对固定候选 $`n`$，使 $`n\in J_p`$ 的素数至多 $`O(Y/\log X)`$，由普通短区间 Brun–Titchmarsh。再用 $`\sum_{m\le Z,d\mid m}W_*(m)\le Z\sum_e c_e/[d,e]`$，第一分支取 $`Z=3X/q'`$，第二分支取 $`3X`$，正好抵消概率中的 $`q'`$ 或 1。由此对 $`\lambda=0.9r`$ 展开 $`J^\lambda`$ 的 Euler 因子得
$`\mathbb E J^\lambda\ll_r\prod_s(1+O_r(s^{\lambda-r-1}))\ll_r1`$。截断改变概率 $`\ll X^{-1.8r/(r+2)}=o(X^{-1/2})`$。此后 $`I'_p\le3X^{2/(r+2)}`$。取 $`\mathbb Z/N'_p`$ 中由 $`I'_p`$ 生成的子群即可。各 $`p`$ 独立抽样，Hoeffding 和并集界使上述 $`O(U)`$ 项频率同时仅偏离期望 $`O(X^{-1/2}\log^2 X)`$，同时保住正比例的临界支。故存在确定选择。$`\Box`$

**证据边界。** 这个模型是小模平方自由整除统计、Hasse 区间与聚合高度界不足以推出尾小的 Type A 反例。它没有指定实际 $`E`$，未满足全部带 $`p`$ 剩余类条件的 Chebotarev、每个关系向量的高度约束、真实 EDS 或 §5 的带常数双矩。尤其 $`a'_p=p+1-N'_p`$ 呈单侧分布，未要求 Sato–Tate。不能从这里推论真曲线上的猜想为假。

### 9.3　保留符号和张量坐标以后

以下先取秩六。在 $`L\asymp X^{1/4}`$，(3.5) 每层 $`O(L\sqrt X)`$，$`\asymp L/\log L`$ 层正好付 $`O(X/\log X)`$。取光滑非负权覆盖素数块，主项总和 $`\ll\pi(X)/(L^6\log L)`$，每层余项的负部不超过其主项。故直接在不同 $`\ell`$ 的**最终计数余项**间期待大量正负抵消没有依据。有效抵消要发生在还保留 Frobenius 信息的展开中。充分条件是

```math
\sum_{\ell\asymp L} R_\ell=o(X/\log X),\qquad\text{或}\qquad
\sum_{\ell\asymp L}\lvert R_\ell\rvert ^2=o(XL^3/\log L).
```

后一式乘层数后开方即得前一式，任意发散对数节省都够。有限个倍数块覆盖给定 $`c,C`$。无新输入时把双层个别误差逐项绝对求和，单行已有 $`\sqrt X L^3/\log L`$ 的量级。去对角、中心化或把所有交集设为空都没有控制一阶超额。

**另一个有符号的有限群反例。** 只问各特征期望满足逐项平方根费用时，甚至所有单层不可约特征都可同时测试。令 $`\mathcal L`$ 为临界层集，$`m=\lvert \mathcal L\rvert`$。从独立 Haar 直积出发，以固定概率 $`\theta>0`$ 在均匀选中的一层改用 $`N`$ 上均匀元的随机共轭，其余仍 Haar。每个非平凡单层不可约特征的期望正好是

```math
\frac{\theta}{m}\dim U^N\le \frac{\theta\dim U}{m\ell}
\ll \dim U\,\frac{\log X}{\sqrt X}.
```

支撑至少两层的不可约张量期望为零。任一非负置换特征的偏差至多同量级乘维数。失败并集概率却 $`\ge\theta`$，固定小层甚至可以原封不动独立附上。该构造给出了逐特征界允许同时同号的具体分布。它与上一段的 Hasse 模型是**两个不同的反例**，没有把它们拼接成一条真实素数序列。

**反例的范围。** Type A 只及上述弱化的统计命题。§9.2 没有真实 $`p\bmod\ell`$、全套分解域联合 Frobenius、每个 $`z`$ 的分母约束或零点谱。不能据此否定 Dedekind ERH 连同完整高度理论蕴含 (11.1) 的可能。真实问题属 Type B。本文没有取得跨层的 $`\log\log X`$ 节省。

## 10　Bridge 1F　单点、薄族和可检验的变体

### 10.1　固定点的阶

由 (4.1)，对每个固定非挠 $`P`$ 和任意 $`f(p)\to\infty`$，密度一有

```math
 \operatorname{ord}_p(P)\ge p^{1/3}/f(p),\qquad
 [E_p:\langle\bar P\rangle]\le (1+o(1))p^{2/3} f(p).
```

在二分块上用该块的 $`f`$ 下确界，再求和即可。此指数已属 [Akbary–V. K. Murty Prop. 1.2](https://www.cs.uleth.ca/~akbary/npr.pdf) 类型。这些估计没有达到 $`p^{1/2+\delta}`$。[Kurlberg–Pomerance](https://arxiv.org/abs/1108.5209) 讨论整数的乘法阶，[Freiberg–Kurlberg Thm 1.1](https://kurlberg.github.io/eprints/ecexp.pdf#page=2) 给的是群指数 $`e_p`$ 的平均 $`\sum_{p\le X}e_p=c_E\operatorname{Li}(X^2)+O_E(X^{19/10}\log^{6/5} X)`$。指定点即使在循环群中也可有任意给定的约数阶，不能把 $`e_p`$ 代入以上公式。对任何固定 $`C`$，取 $`\ell>C`$ 的一个满像层，正密度素数有 $`\ell\mid I_p`$，所以“$`I_p\le C`$ 密度一”实际为假。固定 $`C`$ 的正下密度版本对任意可容 $`P`$ 本文未证。

**临界常数的一个推论。** 由 (6.1)，对 $`c=\widehat h(P)`$ 有

```math
 R_m:=\sum_{\substack{p\ {\rm good}\\\operatorname{ord}_p(P)=m}}\log p
     =cJ_2(m)+o(m^2).
```

事实上 $`\sum_{d\mid m} R_d=cm^2+o(m^2)`$，反演后由 $`\sum_{k\ge1}k^{-2}<\infty`$ 控制误差。再由 $`J_2(m)=\sum_{k\mid m}\mu(k)(m/k)^2`$ 求和，$`\sum_{m\le M}J_2(m)\sim M^3/(3\zeta(3))`$。于是每个固定 $`z>0`$ 满足

```math
 \liminf_X\frac{\#\{p\le X:\operatorname{ord}_p(P)> z p^{1/3}\}}{\pi(X)}
 \ge 1-\frac{\widehat h(P)z^3}{3\zeta(3)} . \tag{10.1}
```

先用 $`m\le z X^{1/3}`$ 控制反面 $`\log p`$ 权，再舍 $`p\le X/\log^2X`$ 并除以 $`\log X-2\log\log X`$。这只改常数，不宣称首创。对 §5.5 中每个指定点，$`z=1`$ 给出大于 $`0.47`$ 的下界。

**光滑性充分假设。** 若指标有素因子落入

```math
 \left(X^{1/4}/\log^2 X,\ X^{2/3}\log^2 X\right] \tag{10.2}
```

的二分块素数为 $`o(X/\log X)`$，(3.6)、(4.1) 就给单点完整密度。可用更强的条件“$`N_p`$ 无此窗素因子，除密度零外”代替，但随机整数类比也不支持随意假设后者。一个较合理的子族版本是，若某子集 $`\mathcal A`$ 上 $`P^+(N_p)\le p^{1/4}/\log^2 p`$，并且对每个固定小筛，$`\mathcal A`$ 中通过者相对**全部素数**的密度存在为 $`d_y`$，则在 $`\mathcal A`$ 中生成者相对全部素数的密度为 $`\lim_y d_y`$，由 (3.6) 夹逼。不假定 $`\mathcal A`$ 正密度或与小筛独立。

### 10.2　固定曲线上移动的有理单点

**命题 10.2。** 令 $`R_1,\dots,R_d`$ 为同一非 CM 曲线上独立的有理点，$`d\ge7`$，$`\Lambda=\sum\mathbb ZR_i`$。令
$`P_t=R_1+tR_2+\cdots+t^{d-1}R_d`$，$`t\in\mathbb Z`$。用 (2.6) 定义各自的形式常数 $`D_t`$。则对任意连续 $`M\ge1`$ 个整数 $`t`$，

```math
 \frac1M\sum_t\left\lvert \frac{\pi_{E,P_t}(X)}{\pi(X)}-D_t\right\rvert 
 \ll_{E,\Lambda,\varepsilon} X^{-1/46+\varepsilon}+\frac1M . \tag{10.3}
```

固定公差的算术级数也成立，常数允许依赖公差。这里的 $`\Lambda`$ 附带固定基。$`M=M(X)\to\infty`$ 可任意慢。结论为同一观察尺度下几乎所有参数逼近各自常数，不允许据此交换极限。

**证明。** 对 $`\Lambda`$ 取 (2.1) 的有限块，包含公差素因子。$`P_t`$ 的系数首项为 1，因此每个块外素数都有满像单点投影。块内的条件仅取决于有限多个剩余类。分歧支持和 (3.1) 一致。只在 $`p>X^{11/46}`$ 上先做小筛，舍掉更小的 $`p`$ 的误差足够小。记 $`Z=X^{1/32}`$，$`L=X^{11/46}`$。

- 对 $`\ell\le Z`$，重复 §4 的 $`T=Z`$ 截断证明，$`r=1`$ 的主项尾 $`O_\varepsilon(X^{1+\varepsilon}/Z)`$，见证合成至 $`Z^2`$，误差 $`O_\varepsilon(X^{1/2+\varepsilon}Z^4)`$。结果一致给计数 $`D_t\operatorname{Li}(X)`$ 加上述误差。对 $`Z<\ell\le L`$，(3.5) 或其尖截断给总界 $`O_\varepsilon(X^{1+\varepsilon}/Z+\sqrt X L^2 X^\varepsilon)`$。
- 对 $`\ell>L`$，先删 $`\ell\mid [E_p:\Lambda_p]`$ 的并集，由 (4.1) 至多 $`O((X/L)^{9/7})=O(X^{45/46})`$。再删 $`E_p[\ell]`$ 维数二的素数。到 $`X^{1/3}`$ 用挠点域的完全分裂估计，得 $`O_E(X/L^3+X^{5/6}\log^2 X)`$。更大 $`\ell`$ 有 $`\ell^2\mid N_p,\ \ell\mid p-1`$，故 $`a_p\equiv2\bmod\ell`$ 且 $`p\equiv a_p-1\bmod\ell^2`$。逐迹计数给

```math
 \sum_{X^{1/3}<\ell\le\sqrt{2X}}
 O\big((\sqrt X/\ell+1)(X/\ell^2+1)\big)\ll X^{5/6}+\sqrt X\log X .
```

- 其余情形若 $`\ell\mid N_p`$，则 $`E_p/\ell E_p`$ 一维，$`\Lambda`$ 映满，$`P_t`$ 失败等价于一个非零次数至多 $`d-1`$ 的多项式模 $`\ell`$ 消失。每个 $`p`$ 至多四个 $`\ell>L`$，每个所占比例 $`\le(d-1)(1/\ell+1/M)`$。此论证对 $`\ell=p`$ 也有效，未调用分歧处的 Frobenius。

合并除以 $`\pi(X)`$，并用 $`\lvert \operatorname{Li}(X)-\pi(X)\rvert \ll\sqrt X\log X`$ 即得。$`\Box`$

同样的证明给立方盒 $`P_{\mathbf a}=\sum a_iR_i`$，$`1\le a_i\le M`$，限本原向量 $`\gcd(a_i)=1`$。单点投影对每个 $`\ell`$ 非零，大素条件固定其余坐标后对一个系数为非零的一次式。盒中本原比例有统一正下界（非本原比例至多 $`\sum_{n\ge2}n^{-d}`$）。故同样在盒平均下有 (10.3)。若 $`d=1`$，$`tP`$ 生成必先有 $`P`$ 生成，这种同一直线上的倍点平均没有解除原障碍。

### 10.3　固定候选人和低秩子群的上密度

以下论证可在 $`(X/2,X]`$、全 $`p\le X`$ 或 §5 的固定窗口中使用。取 $`Z=X^{1/4}/\log^2 X`$。除 $`o(\pi(X))`$ 个素数外，$`N_p`$ 至多有**三个**不同素因子超过 $`Z`$。证明如下。令 $`Y_p`$ 为 $`(\log^{10}X,X^{1/24}]`$ 内整除 $`N_p`$ 的素数个数。用 (2.4) 及 (2.1)，对不同 $`s,t`$ 的联合主项是 $`b_sb_t`$。用全域尖截断 Chebotarev，哪怕付 $`(st)^4\sqrt X\log^2X`$，全部单项、双项误差合计 $`\ll X^{1/2+10/24}\log^2 X=o(\pi(X))`$。故 $`\mathbb E Y_p=\mu+o(1)`$，$`\operatorname{Var}Y_p=O(\mu)`$，其中 $`\mu=\sum b_s\to\infty`$，误差为幂小量。Chebyshev 得 $`Y_p\ge1`$ 于密度一。四个大因子再乘这个因子将超过 $`2X`$。在固定 $`H`$ 的窗口，密度零例外贡献 $`o_H(1)`$ 权。

**七维薄族。** 在命题 10.2 令 $`d=7`$，取任意有限互异整数集 $`\mathcal T`$。除 $`o(\pi(X))`$ 个 $`p`$ 外，$`\Lambda`$ 无 $`\ell>Z`$ 的指标失败（(4.1)），也无大素数的二维挠点（§10.2）。每个大素数至多杀掉六个 $`t`$，因为固定互异整数模充分大素数仍互异。若第 $`i,j`$ 两个不同大素数分别杀掉 $`k_i,k_j`$ 个参数，则

```math
                        k_i+k_j\le9 \tag{10.4}
```

也在删去零密度集合后成立。否则两组参数对应向量各自线性独立（Vandermonde），其有理张成空间交维数至少三。取交中三个独立整向量，清分母后对应的点在两组生成的格内。两个大素数都整除这固定秩三格的指标，故其像大小 $`\le2X/Z^2`$，(4.1) 给 $`O((2X/Z^2)^{5/3})=o(\pi(X))`$。对固定 $`\mathcal T`$ 只有有限多种交格。在过了小筛的候选中，三组相加至多 $`\lfloor27/2\rfloor=13`$，两组或一组更少。

若 $`\mathcal T`$ 的全部候选**联合可容**，即有限层联立通过比例的极限 $`D_{\mathcal T}>0`$，则任意 14 个这样的点的成功素数集的并有正下密度。事实上先做固定小筛，(3.6) 删除余下至 $`Z`$ 的失败，只损失 $`o_{y\to\infty}(1)`$ 的上密度，再用 (10.4)。这个论证给并集下密度 $`\ge D_{\mathcal T}`$。有限并集有正下密度保证至少一个固定候选有正上密度。对同一无限族，若每个有限子集联合可容，则至多 13 个参数上密度为零。

**明确的 14 点。** [Rubinstein 七维记录表，最小 naive height 第 1 行](https://www.math.uwaterloo.ca/~mrubinst/elliptic_curves/records/rank_7.html) 给

```math
 E':y^2+y=x^3-1387x+68046,\qquad
 R_i=(-49,135),(-47,171),(-44,209),(-16,293),(13,228),(21,219),(43,296)
```

（按此顺序）。$`\Delta'=-1829517077483=-3527\cdot518717629`$，两因子为不同素数，且与 $`c_4`$ 互素，$`N_3=7,N_5=10`$。无二挠，$`j`$ 非整。附录 A 给独立性核查。取 **$`t=1,\dots,14`$**。事实上任意有限组参数都联合可容。Serre Prop. 23 给每个线性像全满（若 $`\ell=3,5`$ 用另一处，$`\ell=2`$ 用 3）。在任意有限层，取模 2 的三循环和每个奇素数层的 $`-I`$。为严谨处理纠缠，这组矩阵确可同时实现，证明如下。

1. 可先补入 $`2,3`$。$`S_3`$ 每个非平凡商都有二次商，它对应 $`\mathbb Q(\sqrt{\Delta'})`$。模 3 的 $`\mathrm{SL}_2`$ 由三阶幺幂生成，故唯一二次商经行列式，对应 $`\mathbb Q(\sqrt{-3})`$。两域不同，由 Goursat 得两层线性直积。其导群为 $`A_3\times\mathrm{SL}_2(\mathbb F_3)`$。后一个等式可用对角元与初等幺幂取交换子，得到上下两个根群。
2. 添 $`\ell\ge5`$ 时旧群阶素于 $`\ell`$。新层的单独作用核含 $`\mathrm{SL}_2(\mathbb F_\ell)`$，该群完美，故也含于联合导群。联合导群向旧导群满射，且任一提升的新坐标行列式为 1，能以单独作用的 $`\mathrm{SL}_2`$ 调整到 $`-I`$。依次实现模 2 三循环、各奇层 $`-I`$。该论证在 $`\ell`$ 为此前域的坏素数时仍然有效。
3. 这些线性元均无特征值 1，任意仿射提升同时通过全部点。于是有限块联合通过率正。块外 $`\le\lvert \mathcal T\rvert \delta_1(\ell)`$ 可求和，每一局部通过率也正。因此每个有限参数集都联合可容，尤其原列表 $`1,\ldots,14`$ 成立。

完美性也能直接看。取 $`a^2\ne1`$ 的非零元，对角矩阵 $`\operatorname{diag}(a,a^{-1})`$ 与上幺幂元 $`u(x)`$ 的交换子为 $`u((a^2-1)x)`$，下幺幂元同理。两组生成整个特殊线性群。因而公共商经行列式分解时，包含特殊线性群的是新坐标单独作用的核。

**低秩方向的另一种表述。** 两个秩六子群若共张成秩七且联合可容，则二者成功集合的并有正下密度。同一大 $`\ell`$ 同时失败时，除二维挠点尾外，它们在一维商中都为零，迫使秩七格失败。不同大素数同时失败时，两个格的交秩五，指标至少 $`Z^2`$，用 (4.1) 即可。更一般地，在任意固定秩 $`d\ge7`$ 的格里，所有可容而上密度为零的固定单点落在有限个维数至多六的有理子空间中。证明是先按 (2.1) 有限块的系数同余类分组。同组任意有限组可容点联合可容，因块外可选无特征值 1 的矩阵，只需另处理各点系数公因子的有限多个素数。贪心选点使任意至多 $`d`$ 个向量独立。对有限个已选点，充分大的 $`\ell`$ 保持这些秩。每个坏超平面至多包含 $`d-1`$ 个点，而每个 $`p`$ 至多有三个大素因子，故选不出 $`3(d-1)+1`$ 个上密度为零的点。选取终止时，其余点被已选点中至多 $`d-1`$ 个的张成空间的有限并覆盖。对维数仍至少七的子空间在其交格内重复，维数逐次下降。对一个给定的低秩格，这不保证它避开例外空间。

### 10.4　六维实例上的固定单点

取 §5.5 的原始基，$`P(t)=\sum_{i=1}^6 t^{i-1}P_i`$。对每个整数 $`t`$，有

```math
 D_{P(t)}\ge \prod_{\ell\le97}(1-\delta_1(\ell))-\frac1{97}>0.43. \tag{10.5}
```

首坐标 1 和饱和性给每层满像。模 2 的单点仿射群是 $`S_4`$，唯一二次子域为 $`\mathbb Q(\sqrt\Delta)`$。模 3 的平移和线性初等矩阵由三阶元生成，故二次商只有行列式，域为 $`\mathbb Q(\sqrt{-3})`$。$`S_4`$ 的非平凡商必有二次商，故这两层无交。再按 §2.1 的次数和分歧归纳添入直到 97 的所有素数，因为唯一坏素数比 97 大。余层用并集界 $`\sum_{n>97}1/(n(n-1))=1/97`$。末个有理数比较见附录 A。

给定大小为 $`m`$ 的任意固定互异参数集，在 §5 的窗口上用 $`w_p`$ 计。小至 $`Z=X^{1/4}/\log^2 X`$ 的单点筛，逐点通过权为 $`(D_{P(t)}+o_H(1))H`$，由固定层 Chebotarev 加 (3.6) 夹逼。若有 $`\ell>Z`$ 使六维格失败，把此 $`p`$ 从每个候选中删去，(5.8) 给每个候选损失至多 $`(0.341+\eta)H`$，对充分大的固定 $`H`$ 和充分大的 $`X`$ 成立。余下删掉二维挠点尾和四个大因子的例外。每个大素数的非零多项式至多五根，故每个 $`p`$ 再损失至多 15 个候选。于是

```math
 \liminf_{H\to\infty}\liminf_{X\to\infty}
 \frac{1}{mH}\sum_t
 \sum_{\substack{Xe^{-H}<p\le X\\\bar P(t)\ {\text{生成}}\ E_p}}w_p
 \ \ge\ 0.43-0.341-\frac{15}{m}. \tag{10.6}
```

取 $`m=169`$ 时右端已严格正。故任意 169 个不同整数参数中，至少一个**固定点**具有正上密度的生成素数，至多 168 个整数参数的上密度为零。推论用的是取定一个 $`H`$ 后并集的正下密度。没有从一列变化的优胜点推出同一点有正下密度。此处使用 (5.5) 的精细版，粗版只保证 §5.5 的六点群结论。

### 10.5　从平均损失改为保住十三人

设 $`T_1,\dots,T_6`$ 是独立点，$`\Lambda=\sum\mathbb ZT_i`$，$`P(t)=\sum_{i=1}^6t^{i-1}T_i`$。对任意固定有限互异参数集，令 $`d_{13}`$ 为所有有限层小筛中**至少 13 人各自通过全部所筛层**的比例极限。该极限由事件单调递减存在。若

```math
d_{13}>C_{\rm cert}(\det Q_\Lambda),
\tag{B1}
```

则候选成功集合之并有正自然下密度，至少一名固定候选有正自然上密度。

证明沿用 §10.3 的删素，先删 $`\ell>Z`$ 使整格失败的 $`p`$，用加强的 (5.8) 控制权。在其余大素数处，一维商给出非零泛函。它在参数向量上的值是一个非零的至多五次多项式，最多淘汰五人。**把 (10.4) 用在六维**。若 $`k_i+k_j\ge9`$，对应秩至少三的固定交格，原估计 $`X^{5/6+o(1)}`$ 仍成立。故 $`k_i+k_j\le8`$，最多三组总计 **12**。当至多两组时更少。小筛通过者不少于 13 就留一人。固定层到 $`Z`$ 的差由有限多个点各自的 (3.6) 在固定 $`H`$ 下趋零，或先选 $`y`$ 使单位权损失 $`O_{\mathcal T}(y^{-1})`$ 足够小再取 $`H`$。$`d_{13}-C_{\rm cert}>0`$ 给固定窗口的正余量，再用 §5.4。没有假设临界失败和小筛独立。

### 10.6　饱和与调节子

在 $`E`$ 用原六点，在 $`E'`$ 取 §10.3 的前六点。以下是六维子格证书，未用数据库给出的整群秩。

**$`E'`$ 的饱和性。** 一般写 $`y^2+y=x^3+Ax+B,\ c=4B+1`$。对于 $`E'`$，$`A=-1387,c=272185`$，倍点对为

```math
(a,b)\longmapsto\left((a^2-Ab^2)^2-2cab^3,\ b(4a^3+4Aab^2+cb^3)\right).
\tag{B2}
```

§5.5 的互素证明逐字适用，因为 $`\Delta'`$ 也平方自由。令 $`M=\max(\lvert a\rvert ,b)`$，则 $`M^4/1000\le M(2P)\le3\cdot10^6 M^4`$。上界逐项相加，下界在 $`x\le0`$ 或 $`0\le x\le1`$ 用平方项。$`1\le x\le100`$ 用 $`4x^3-5548x+272185>190000`$（极小点 $`\sqrt{1387/3}`$），大于 $`100^4/1000`$。$`x\ge100`$ 用 $`1-544370/100^3>1/1000`$。

$`M\ge257`$ 时 $`(\log257)/2-\log1000/6>1.5`$。枚举 $`M\le256`$ 有 46 个横坐标，$`M_3`$ 最短比特数 381，故也大于 1.5。前六点 $`M_3`$ 比特数为 $`405,403,402,392,381,381`$，每点高度小于 $`2.3`$。于是饱和指数小于 $`384(2.3)^3/(\pi^3(1.5)^3)<45`$。下表对 $`E'`$ 的前六点给足所有可能素因子的证书。每项是六个测量素数，算法与附录 A相同。

| $`\ell`$ | $`E'`$ 的六个测量素数 | $`\ell`$ | $`E'`$ 的六个测量素数 |
|---|---|---|---|
| 2 | 5,17,31,37,67,149 | 3 | 7,31,47,67,109,113 |
| 5 | 5,43,47,53,79,109 | 7 | 19,23,31,73,101,167 |
| 11 | 17,43,83,149,211,307 | 13 | 53,67,103,137,197,337 |
| 17 | 11,101,113,223,277,373 | 19 | 13,79,151,491,499,521 |
| 23 | 37,587,647,691,797,1097 | 29 | 97,313,557,691,743,761 |
| 31 | 599,1279,1499,1871,1993,2389 | 37 | 359,383,547,593,631,919 |
| 41 | 107,619,1049,1181,1493,2029 | 43 | 157,257,1031,1117,2099,2267 |

故两格均饱和，奇层和二层 Kummer 论证给每个六点仿射像全满。模 2 满群 $`V^6\rtimes S_3`$ 的任何二次商都杀平移，因为 $`V`$ 的余不变量为零。更一般地，**每个非平凡商都有一个二次商**。若商再模平移像后非平凡，则用 $`S_3`$ 的商。否则商是平移像，为初等二群。模 3 的二次商仅经行列式。两条曲线的判别式二次域均非 $`\mathbb Q(\sqrt{-3})`$，故每条曲线上 2、3 两个六点层彼此独立。由 §1.1，$`E`$ 可逐层独立加至 10000，$`E'`$ 可加至 3001，都在各自最小坏素数之前。这里不假定越过坏素数仍独立。

**严格的调节子上界。** 只用整数比特数，避免浮点特征值判断。对 $`T_i`$ 和 $`T_i+T_j`$ 计算 $`M_j`$，此处倍点次数取 $`E`$ 的 8 和 $`E'`$ 的 5。和点横坐标为 $`((y_i-y_j)/(x_i-x_j))^2-x_i-x_j`$。下列比特数第二行按 $`(1,2),(1,3),\ldots,(5,6)`$ 的字典序。

```text
E    333134 306835 303405 319592 324615 327149
     780877 799452 697874 513778 1017983 310259 878007 636990 701053 465025 334222 869982 450986 526586 316470
E'   6489 6475 6454 6257 6097 6105
     8999 13341 17297 8300 10910 11537 16988 15062 14497 6708 9416 13689 16062 6157 12520
```

$`b`$ 比特给 $`[(b-1)\log2,b\log2]`$。以 $`0.69314718<\log2<0.69314719`$ 外包，除二后，$`E`$ 向下、向上分别放宽 $`37/60,117/60`$，$`E'`$ 两侧均放宽 $`15/6`$，最后除 $`4^j`$。由极化形成每个 $`Q_{ij}`$ 的区间 $`[l_{ij},u_{ij}]`$。取中点阵 $`Q_0`$，$`\epsilon=\max_i\sum_j(u_{ij}-l_{ij})/2`$。对称误差谱范数至多该最大行和，故 $`0<Q\preceq Q_0+\epsilon I`$，可取右侧行列式作上界。有理运算给

| 格 | $`\det(Q_0+\epsilon I)`$ 上界 | $`R^{1/6}`$ 上界 | (A2) 的 $`C_{\rm cert}`$ 上界 |
|---|---:|---:|---:|
| $`E`$ | 2.491002 | 1.165 | 0.225 |
| $`E'`$ 前六点 | 12.118007 | 1.516 | 0.263 |

甚至 $`E`$ 只用五次倍点可得 $`R^{1/6}<1.183`$，$`C_{\rm cert}<0.227`$，仍够下文。对数上、下有理界可用 $`\log 2=2\sum_{k\ge0}3^{-2k-1}/(2k+1)`$ 和几何尾检验。

**再收窄一次。** 八次倍点的上端约 $`2.49100106896`$，打印六位小数会把它向下舍入。对第一条曲线把同一递推多做一步，仍用上述有理端点及行和。九次倍点给

```math
2.483608<2.4863440<\det(Q_0-\epsilon I)\le R\le\det(Q_0+\epsilon I)<2.4881966<2.491001.
```

这是额外的区间计算。脚本原有八次倍点界已够证明 $`C_{\rm cert}(E)<0.225`$。

### 10.7　两条曲线的显式 13 点

在上述任一六维格中，**任取 13 个互异且模 6 同余的整数**。当 $`\ell`$ 层 $`\operatorname{rank}(g-I)=1`$ 时，六个商平移独立均匀，故在一维商中得到均匀的次数至多五多项式。若 $`d`$ 是这些整数的模 $`\ell`$ 不同值数，任意 $`j`$ 处同时为零的概率恰为 $`\ell^{-\min(j,6)}`$，由 Vandermonde 和包含零多项式可见。$`g=I`$ 时单点全失败。于是全部通过的局部概率为

```math
q_\ell(d)=1-\frac1{A_\ell}-
\frac{\ell^3-2\ell-1}{A_\ell}
\sum_{j=1}^d(-1)^{j+1}\binom dj\ell^{-\min(j,6)} .
\tag{B3}
```

它随 $`d`$ 非增，因为可在同一个 $`\mathbb F_\ell`$ 内嵌套评价集合且概率只依赖大小。2、3 取 $`d=1`$，以后取 $`\min(13,\ell)`$。由层独立和并集尾，

```math
d_{13}\ge\prod_{\ell\le3001}q_\ell(d_\ell)-13/3001>0.2661848>0.263.
```

乘积为 $`0.2705167117\ldots`$，尾用 $`\sum_{n>3001}1/(n(n-1))`$。据 (B1)，两条曲线的 $`P(6),P(12),\dots,P(78)`$ 各自至少一人有正上密度。点互异、无挠由基点独立。每个模 6 类内的零上密度参数至多 12 个。对 $`E'`$，这是新的六维构造，对原七维族的“至多 13 个例外”没有作同量词的加强。

### 10.8　原六维多项式任意 17 人

这一步保留 §10.4 的“任意互异整数”量词。用小素层的完整分布代替每人平均再扣整段。先过 $`2,3,5,7`$。若剩 $`n\ge13`$ 人，$`7<\ell\le10000`$ 各层独立于上述信息，每个剩余者的失败率是 $`\delta_1(\ell)`$。有

```math
\sum_{7<\ell\le10000}\delta_1(\ell)
\le\sum_{7<\ell\le10000}\frac1{\ell(\ell-1)}<0.033.
```

按预期损失数和 Markov，余下至少 13 人的条件概率下界 $`h(n)=\max(0,1-0.033n/(n-12))`$，$`n<13`$ 置零。无需各点独立。超过 10000 的有限筛层最后统一扣 $`17/10000`$，再取极限。

对 $`s=7,5,3,2`$ **逆序计算条件概率下界**，实际筛选顺序为 $`2,3,5,7`$。给定 $`n`$ 名幸存者，按模 $`s`$ 分成 $`d\le s`$ 个非空类，重数 $`b_1,\ldots,b_d`$。在秩差一分支，均匀多项式中**非零**且在指定 $`i`$ 类恰好为零、其他评价类非零的个数

```math
w_s(d,i)=\sum_{j=0}^{\min(d-i,5-i)}(-1)^j
\binom{d-i}{j}(s^{6-i-j}-1),\qquad i\le5 .
```

$`i>5`$ 取零。这由对其余类容斥并始终扣掉零多项式得到。零多项式和 $`g=I`$ 都使下一步价值为 0。写 $`c_s=s^3-2s-1`$。把旧下界 $`h`$ 同时更新为

```math
\min_{b_1+\cdots+b_d=n,\ d\le s}
\left[
\frac{A_s-c_s-1}{A_s}h(n)
+\frac{c_s}{A_s s^6}\sum_{J\subseteq[1,d]}
w_s(d,\lvert J\rvert )h\!\left(n-\sum_{j\in J} b_j\right)
\right].
\tag{B4}
```

$`n<13`$ 保持零。对任一已实现的历史，下一素层独立，余下名单虽变，按所有整数分拆取最小仍给下界。没有假定各素数上最差分拆可同时发生。

以下每个数为精确有理递推乘 $`10^7`$ 后向下取整，递推内部不舍入。

| 逆推至 $`s`$ | $`13`$ | $`14`$ | $`15`$ | $`16`$ | $`17`$ |
|---|---:|---:|---:|---:|---:|
| 7 | 5093938 | 6860312 | 7615870 | 8025754 | 8331047 |
| 5 | 4269946 | 5750593 | 6383932 | 6883662 | 7330729 |
| 3 | 2928998 | 3944658 | 4379101 | 4721895 | 5028563 |
| 2 | 1342457 | 1807968 | 2007088 | 2164202 | 2304758 |

因此 $`d_{13}\ge0.2304758-0.0017=0.2287758>0.225`$。由 (B1) 得 **任意 17 名中有一名固定点正上密度**，整族至多 16 名零上密度。相应长固定窗口的权余量严格大于 $`0.0037H`$（把趋零误差取到足够小）。该数字不可直接报为自然密度。表中 $`n=16`$ 的下界不够，不能以同一表宣称任意 16 人。

**17 是 (B1) 加 (A1) 的最小统一人数。** 这有一个真实的有限层反例。令 $`W=\prod_{\ell\le997}\ell`$，取 16 个不同整数 $`t=i+jW`$，$`0\le i,j\le3`$。在不超过 997 的各层，固定 $`i`$ 的四个点有相同的商平移，因而成组同生同灭。只要其中任何一层淘汰一人，至多剩 12 人。所以这一组的

```math
d_{13}\le\prod_{\ell\le997}q_\ell(\min(4,\ell))
=0.2212189790\ldots<0.2213.
```

在 $`E`$ 的八次倍点外包中，$`Q_0-\epsilon I`$ 六个顺序主子式均正，行列式大于 $`2.48`$，故 $`R>2.48`$。代入 (A1) 和 $`m_6<15.293571`$ 得

```math
C_*^5=\frac{\pi^9\sqrt R}{48\cdot8^3m_6^3}>\frac{3.14159^9\cdot1.574}{48\cdot8^3\cdot15.293571^3}>0.2215^5 .
```

由单调性，取其任一更小子集也不能满足该判据。因此即使精确知道六维极小能量，若仍以 13 人通过小筛为门槛、用不带小筛条件的这两个矩扣整格尾，就不能保证任意 16 人。这只排除该充分条件的普适性。它没有给出 16 个实际零上密度点，也没有排除专门选择的更短名单。

### 10.9　为什么没有把 13 直接改成 10

**平均法的检验。** 对七维，13 的最坏覆盖是 $`(5,4,4)`$，仍满足两两和不超过 9。单纯比较 $`\sum D_t`$ 和每素数最多 13 人无法证明 $`m\le13`$。若在通过小筛的正比例集合中证明大因子至多两个，则由 (10.4) 确可取 10。六维的最坏覆盖是 $`(4,4,4)`$，两两交至少二维，但 (4.1) 对秩二只给 $`(2X/Z^2)^2\asymp X\log^8X`$，二分后仍超目标，不能说密度零。若六维同一人群另有至多两个大因子，最多杀八人。改变点列时一般位置已让单层任意 $`d-1`$ 个点可落入一个超平面，退化成更小有理张成空间会引入整格失败。没有据此证明所有配置都不能取 12。

**光滑除数检验。** 四个大因子不可能的原证利用的是很小的附加因子。要排除三个，需要一个与它们互素且超过 $`2X/Z^3=2X^{1/4}\log^6X`$ 的因子。$`X^{1/4}/\log^2 X`$ 级别只在提高大因子门槛后才够。把门槛提高至 $`X^{1/4}\log^2 X`$ 使 (3.6) 的余项相对于 $`\pi(X)`$ 达 $`\log^4X`$ 级，不能无代价跨越。整七维格的大素数尾小不意味着每个单点也小。

去掉点的平方自由联合估计可把 (4.2) 替换为 $`b_s`$ 乘积的版本，每个模 $`d`$ 费用至多 $`d^{1+o(1)}\sqrt X`$ 乘对数。**一个** $`d\to\infty`$ 的主项比例趋零。两枚相乘落在 $`D<d\le2D`$ 时逐项求和的预算为 $`\sqrt X D^{2+o(1)}`$。取固定幂 $`D=X^{1/4+\epsilon}`$ 超支 $`X^{2\epsilon}`$，取 $`D\sim X^{1/3}`$ 超支 $`X^{1/6}`$。大约 $`X^{1/4}\log^{10}X`$ 的窄段，即使只取各自处于固定正幂区间的半素数，节省的对数也不够，且固定倍数的单段主项仅 $`O(1/\log X)`$ 比例。强行固定一枚趋大的因子又损失正比例。二阶矩只算 $`\ell_1,\ell_2\le X^{1/8-o(1)}`$ 时，所见的两枚之积未达门槛。

**一个精确的矩障碍。** 把 $`\log s`$ 除以 $`\tfrac14\log X`$。在任意与 0 分离的固定区间内，已知联合整除主项只对 $`\sum u_i<1`$ 给阶乘矩密度 $`\prod du_i/u_i`$，小素数的一阶总质量趋于 1。取均匀随机 $`n`$ 元置换，长度 $`j`$ 的循环数为 $`C_j`$。直接数指定的不交循环有

```math
\mathbb E\prod_j(C_j)_{a_j}=\prod_j j^{-a_j}\quad
\text{若 }\sum j a_j\le n,\qquad \sum jC_j=n\ \text{恒成立},
```

其中下标为下降阶乘。按 $`j/n`$ 取极限给上述全部内域矩，且归一总质量恒为 1。因此即使取得全部内域矩，也不能只凭这些极限推出正比例严格超出 1。该反例只针对归一极限矩，未模拟临界线附近的精确对数误差。在小筛条件下也不能把一个无条件正密度事件径直与指定小筛相交。

**剩余的可检验目标。** 若要保留原 $`E'`$ 的七维族并降至 13，在 $`5+4+4`$ 的情形两对和为 9。对两个固定秩二交格，除可任意压低的上密度外，(4.1) 迫使 $`\ell_1\ell_2,\ell_1\ell_3\ll X^{1/2}`$。由单点 (3.6) 还可令每个杀人素数 $`\gg X^{1/4}`$，两界合起来三者都在固定倍数窗。因而若能证明**三个**不同群阶素因子在该窗内同时出现是小量，原七维族 13 人即够。六维的 $`4+4+4`$ 同理。这里只有充分条件，不把“同时三枚”与 (11.1) 的整格单枚相混淆。

## 11　缺失的临界窗估计

**第一个真正缺少的估计。** 对秩六，取任意固定 $`0<c<C<\infty`$，只须证明

```math
 \#\{p\in(X/2,X]:\exists\,c p^{1/4}\le\ell\le C p^{1/4},\ \ell\mid I_p\}
                  =o_{c,C,E,\Gamma}(\pi(X)). \tag{11.1}
```

两头按 (5.2) 或 (3.6)、(4.1) 分别取 $`c\downarrow0,C\uparrow\infty`$。只要该窗有平均的群阶 Brun–Titchmarsh 上界就已足够。等价尺度的另一条充分条件是把 (9.1) 在每个固定临界倍数窗加强为 $`o(XL^3/\log L)`$，因素数个数 $`\asymp L/\log L`$，Cauchy 后即为 $`o(X/\log X)`$。对于秩五，在 $`X^{1/4-o(1)}`$ 至 $`X^{2/7+o(1)}`$ 有 (9.1) 且 $`\sigma>1/2`$ 就够。§9.1 表给更低秩的预算。

**判据的强弱。** 若目标是给任意可容子群一个统一的充分秩，目前推导在正下密度与完整渐近两个问题上都给 7。若允许逐例检查调节子与局部密度，正下密度已能做到秩 6。若只要求找到某个固定非挠点使生成素数无穷多，§10.3、§10.7 和 §10.8 的有限选择给出秩一子群的存在性，但其环境曲线分别有至少七个和六个独立有理点。这与要求曲线本身的 Mordell–Weil 秩为一也有区别。

## 附录 A　怎样逐项复算

对第一条曲线，按 $`\ell=2,3,5,7,11,13,17,19,23`$ 顺序，下面每行给六个测量素数。用 §5.5 的投影，取首个非零像作基，离散对数只需顺次相加至 $`\ell-1`$。把新行减去旧主元行的倍数，取最左非零项归一化。九组均留下六个主元。

```text
5 7 11 23 37 47
23 41 71 83 103 131
5 7 13 23 59 199
59 101 107 109 151 163
251 401 409 433 727 751
157 239 367 433 443 601
41 257 281 421 503 571
73 137 227 311 523 661
17 37 71 131 599 751
```

小高度枚举时取 $`1\le z\le\sqrt{M_{\max}},b=z^2`$，遍历 $`\lvert a\rvert \le M_{\max}`$ 且 $`(a,z)=1`$。检查 $`4a^3+4Aab^2+cb^3`$ 是非负平方，因为乘上的 $`b^3`$ 本身是平方。再用 (B2) 三次即可。

六维检验中每行测量只使用群阶恰含一次的素因子，允许 $`p=s`$，这里仅计算有限群同态。七维检验另用二下降。若 $`f_7(u)=0\bmod p`$，取 $`x-u`$ 的平方类在 $`x=u`$ 处以 $`f_7'(u)`$ 的平方类延拓，在原点取 1。割线或切线代入 $`Y^2=f_7(x)`$ 后在 $`u`$ 处求值，三个交点的平方类乘积为 1。若某个交点是 $`(u,0)`$，约去 $`x-u`$ 再求值，余两者乘积的平方类即 $`f_7'(u)`$（首项系数 4 为平方）。竖线情形由逆点横坐标相同得到。故为群同态。所选七行未遇 $`x=u`$。二进制消元满秩且无二挠即证独立。

第二条曲线的 $`(p,u)`$ 顺次为 $`(5,0),(17,16),(19,4),(19,6),(23,16),(29,24),(31,30)`$。把非平方记为 1，逐行二进制消元得七个主元。这里认证七点独立，不用整群秩的上界。

多项式验根可手工按 $`S_0=F_{\rm res},S_1=S_0',S_{i+1}=-\operatorname{rem}(S_{i-1},S_i)`$ 作至余数零，对另一多项式同做。比较零点右侧最低非零项与正无穷最高项的符号变化次数。格壳枚举写 $`M=LDL^t`$，从最后一个坐标倒推。剩余额度 $`u`$ 时只取满足 $`D_{ii}(z_i+\sum_{j>i}L_{ji}z_j)^2\le u`$ 的整数，每次扣去这一项，末端剔除零向量。这样不会漏掉坐标相互抵消的向量。

## 附录 B　五个模块的证据范围

[核验程序](scripts/verify.py) 与 [原始日志](scripts/verify.log) 对应如下。第一模块枚举 $`\ell=2`$ 的秩一至六和 $`\ell=3,5`$ 的秩一至二。第二模块的浮点显示只用于定位，有理断言以 (A2) 为准。第三模块的行列式显示同样经过舍入。第四模块的 13、17、169 人数值为下界，16 人为上界，均不代表真实密度等于这些小数。

第五模块按 $`5\le p\le2000000`$ 的好素数统计，跳过 2、3。两列整格分别用六点和七点，单点均只用前六点。对数窗指 $`p^{1/4}[(\log p)^{-2},(\log p)^2]`$。整格通过的记录占 98.3771% 和 99.1916%，超过四次根的失败均记录为零。十三点并集分别占 48.8233% 和 49.0613%，逐点约为 43.89% 至 44.06% 和 44.09% 至 44.20%。C++20 扫描在判循环性时有至多 200 次辅助横坐标试探，对大非循环主分量另有规模截断，故下列是确定性程序观测值。纸笔证明不依赖扫描的完备性，尚未作 Lean 4 形式化。

```text

Tool 14 | Non-CM Elliptic Artin, 6D Cohn-Elkies Criterion, 13-Point & Sharp 17-Point Theorems

MODULE 1 - Borel quotient identity W = 1_{C_l} + l*1_{e}, exponents, and Weil-Poitou weights
 [Artin-1] Exhaustive V^r \rtimes GL_2(F_l) identity W=1_C+l*1_e (10 cases, up to 300,000 els): PASS
 [Artin-1] Exponents alpha=(r+4)/(6r+4), kappa_r=(r-6)/(6r+4) (kappa_7=1/46) & a_1..a_4 = (sqrt(3)/2, 7/12, sqrt(3)/6, 1/12): PASS

MODULE 2 - Exact Laguerre Cohn-Elkies certificate (m_6 lower) and E_6 6D shell count (m_6 upper)
 [Artin-2A] Laguerre Cohn-Elkies cert (Sturm roots=0,0): g=0.924980049580 (>0.92498), m_6 > 15.01691017 PASS
 [Artin-2B] E_6 6D trial lattice shells (primal<=28, dual<=60): norm_sum=0.942021139, m_6 < 15.29357048 PASS

MODULE 3 - Explicit curves E (rank 6) & E' (rank 7), saturation, 2-descent, and interval regulators
 [Artin-3] E (rank 6): det_hi=2.491001 det_lo=2.483608 (>2.48) R^(1/6)<1.1650 C_cert<0.2250 PASS
 [Artin-3] E'_6 (rank 7 sub): det_hi=12.118006 R^(1/6)<1.5160 C_cert<0.2630 PASS
 [Artin-3] Saturation PASS: E (9 primes <=23, max_p=751), E'_6 (14 primes <=43, max_p=2389); E' 2-descent rank 7 PASS

MODULE 4 - Exact rational 13-point theorem, 17-point backward DP (B4), and 16-point barrier
 [Artin-4-DP] s=7 floor(10^7 * h[13..17]) = [5093938, 6860312, 7615870, 8025754, 8331047]
 [Artin-4-DP] s=5 floor(10^7 * h[13..17]) = [4269946, 5750593, 6383932, 6883662, 7330729]
 [Artin-4-DP] s=3 floor(10^7 * h[13..17]) = [2928998, 3944658, 4379101, 4721895, 5028563]
 [Artin-4-DP] s=2 floor(10^7 * h[13..17]) = [1342457, 1807968, 2007088, 2164202, 2304758]
 [Artin-4] 13-pt d_13=0.2661848 (>0.263), 17-pt d_17=0.2287758 (>0.225), 16-pt barrier=0.2212190 (<0.2213 < 0.2215 < C_*), 169-pt base=0.4306438 PASS

MODULE 5 - Deterministic C++20 prime scan up to X = 2,000,000 on E (rank 6) & E' (rank 7)
 [Artin-5] E (Rubinstein rank 6) (r=6, good p<=2e6: 148931)
   cyclic_density      = 0.813773 (121196)
   full_Gamma_gen_dens = 0.983771 (146514)
   fail_ell>p^(1/4)    = 0 (0.000000%)
   crit_[0.5,2]p^(1/4) = 0 (0.000000%)
   crit_log_window     = 2417 (1.622899%)
   union_13pt_gen_dens = 0.488233 (72713)
   13-pt individual densities (t=6..78): 0.440029 0.439955 0.440110 0.438915 0.439271 0.440009 0.439841 0.440070 0.439203 0.439049 0.439103 0.440419 0.440587
   13-pt min/max       = 0.438915 / 0.440587
 [Artin-5] E' (Rubinstein rank 7) (r=7, good p<=2e6: 148930)
   cyclic_density      = 0.814255 (121267)
   full_Gamma_gen_dens = 0.991916 (147726)
   fail_ell>p^(1/4)    = 0 (0.000000%)
   crit_[0.5,2]p^(1/4) = 0 (0.000000%)
   crit_log_window     = 1204 (0.808433%)
   union_13pt_gen_dens = 0.490613 (73067)
   13-pt individual densities (t=6..78): 0.440919 0.441993 0.441033 0.441429 0.441624 0.441845 0.442047 0.441825 0.441563 0.441724 0.440858 0.441738 0.441503
   13-pt min/max       = 0.440858 / 0.442047

ALL TOOL 14 CHECKS PASSED.

```

## 附录 B：把生成密度升级为整个商群的分布

记 $`C_p = E(\mathbb F_p)/\Gamma_p`$。原定理 A 只取测试函数 $`1_{C_p=0}`$。新定理 E 同时允许所有绝对值至多一的同构类型测试函数，且统一保留 $`\kappa_r = (r-6)/(6r+4)`$。以下是 [LaTeX 附录](paper/full-quotient.tex) 的证明路线。

1. **素幂与交缠。** 先对真正的 adelic 仿射像证明有限指数：Serre 线性开像给出中心标量；用它杀掉下降的 Kummer 余循环，再用 Mordell–Weil 的 Smith 标准形排除任意层的非零核。只知道大素数处的模素数像满，不足以直接读取整个有限商群。
2. **从线到满射。** 对指数为 $`M`$ 的有限群 $`A`$，用仿射群作用在 $`\mathrm{Sur}((\mathbb Z/M)^2,A)\times A^r`$。其不动点数除以 $`\lvert A\rvert^r\lvert\mathrm{Aut}(A)\rvert`$ 即 $`C_p`$ 中的 $`A`$ 型子群数 $`W_A`$。每个轨道给一个不必正规的数域；归一化后的次数总和是 $`D_A \le \lvert A\rvert^2/\lvert\mathrm{Aut}(A)\rvert`$。次数与判别式的统一估计容许所有复合模数。$`p \mid M`$ 的好素数单独补回，不按不分歧素数处理。
3. **从满射到任意测试。** 在子群格上作 Möbius 反演：$`f(C) = \sum_A a_f(A)W_A(C)`$。截断到 $`\lvert A\rvert \le T`$ 后，规模超标的 $`T`$-光滑部分会把每个小子群扩展为一个 $`(T,T^2]`$ 的大子群。按实际子群的重数记账，避免约数函数遗漏 $`(\mathbb Z/\ell)^2`$ 的 $`\ell+1`$ 条直线；自同构群大小吸收这部分重数。
4. **误差配平。** 取 $`Z = T^2`$，三项（略去 $`X^\varepsilon`$）为 $`XT^{-r}`$、$`\sqrt{X}\,Z^2`$、$`(X/Z)^{1+2/r}`$。最后一项由非零点的分母高度和系数盒抽屉原理给出。令 $`Z = X^{(r+4)/(6r+4)}`$，后两项同阶，第一项不更大，秩七指数为 $`1/46`$；秩六全分布仍为开放问题。
5. **证据边界。** 核验脚本完整枚举四个有限层的 12,360 个仿射元素，核对满射计数、反演与截断。解析步使用 Grenié–Molteni 的统一 Dedekind 素理想估计；本目录未作 Lean 4 形式化。
