# 双点 Elliott 短区间估计的纸笔推导

## 1　先看最后留下的整数

设 $`L=\log X,\ U=\log L,\ e(t)=\exp(2\pi it)`$。全文的一有界积性函数取值在闭单位圆盘内，$`f(1)=1`$，只要求互素乘法，可以随 $`X`$ 变。$`\mu`$ 为 Möbius 函数，$`\Omega,\omega`$ 分别计入和不计素因子重数，$`\lambda=(-1)^\Omega`$。最小、最大素因子记 $`P^-,P^+`$，约定 $`P^-(1)=\infty,P^+(1)=1`$。

固定 $`B,D>0,\ 0<\delta<1,\ 0<\varepsilon<1/2`$。取任意区间 $`I\subset[X,2X]`$，长度 $`H\ge X/L^D`$，端点开闭任选，整数 $`1\le |h|\le L^B,\ 1\le\ell\le L^B,\ b_0\in\mathbb Z`$。不要求剩余类可逆。记

```math
 C_I=\frac{\ell}{H}\sum_{\substack{n\in I\\ n\equiv b_0\pmod\ell}}g(n)f(n+h).
```

在每个 $`p>\exp(L^{1-\delta})`$ 上取 $`-1`$ 的函数称 M 型。若有 $`r=1,2`$ 个 M 型因子，目标为

```math
 |C_I|\ll_{B,D,\delta,\varepsilon} L^{-r/2+\varepsilon}.\tag{M}
```

同样的结论适用于 $`1\le n\le X`$ 的前缀，取 $`H=X`$，只计 $`n+h>0`$。证明为无条件纸面推导，使用下列外部结果，常数因 Siegel–Walfisz 无效。不排除例外模数。

- [Lichtman v1，以下记 L 文](https://arxiv.org/abs/2611.28392v1) 的 (4.8)、推论 7.4 和 (7.9) 用于独立检验相邻 Möbius 对。
- [Hughes v1，以下记 H 文](https://arxiv.org/abs/2612.15815v1) 的引理 14、21–23、25–27、29–31、34–35 提供抽取、大筛、矩、扭曲和与根计数。定理 28 的常数依赖固定移位，故逐步重做其参数核算。随机相位和移位矩阵均出自 H 文。
- 一般函数的基线用伴随稿 *Uniform Quantitative Binary Elliott Correlations and Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics* 的定理 1.1。经典输入取 Iwaniec–Kowalski [Analytic Number Theory](https://doi.org/10.1090/coll/053) 第 5 章和 Tenenbaum [Introduction to Analytic and Probabilistic Number Theory](https://doi.org/10.1090/gsm/163) 的 Mertens、Perron 与第 II.5 章 Selberg–Delange 定理。本文的算例只检验有限等式。

### 从一个素数算起

先取 $`h=1`$。模 $`p`$ 的 $`p`$ 个位置中，$`p\nmid n`$ 有 $`p-1`$ 个，同时不整除 $`n,n+1`$ 有 $`p-2`$ 个。在完整 CRT 周期内，对 $`\log p\in(u,2u]`$ 相乘，用 $`\sum1/p=\log2+O(1/u)`$ 和 $`\sum1/p^2\ll e^{-u}`$，两个漏掉整带的比例分别趋于 $`1/2,1/4`$。实际窗口往往远短于这个周期，必须另算余项。

L 文取 $`u_i=2^{i-1}L^a`$，共 $`B_0=\lfloor(b-a)\log L/\log2\rfloor`$ 带。首 $`3k`$ 个命中唯一确定一种模式，每隔三带取一，起点比至少 $`8>19/3`$。容许漏筛的整数命中有限个带只多出 $`U^{O(k)}`$ 种选择。于是单漏、双漏的质量指数为 $`b-a,2(b-a)`$。为什么不能任意扩大 $`b`$？取 $`J=\lfloor L^j\rfloor,R=\lceil L^\rho/2\rceil`$，开根损失为 $`\exp O(L^{b+j-\rho})`$，路径枚举量的对数为 $`O(L^{\rho+b+j+o(1)})`$。要让前者有界、后者为 $`o(L)`$，可选

```math
 b+j<\rho<1-b-j,\qquad
 (a,b,j,\rho)=(\varepsilon/8,1/2-\varepsilon/8,\varepsilon/32,1/2).
```

两头各留 $`3\varepsilon/32`$。宽度上确界为半次。只看这些带且最后对全漏集合取绝对值的方法会留下相应密度，奇数阶下筛也给同阶数。这不证明混合最优指数就是半次。

记 $`T_i`$ 为第 $`i`$ 侧命中足够多带，$`E_i=1-T_i`$。第一侧提供粗糙 Möbius 消号，第二侧供抽素数，可把 $`T_2`$ 的有符号和压到任意精度。若第二侧也可提供消号，就用

```math
 1=T_2+E_2T_1+E_2E_1
```

再压掉 $`E_2T_1`$。第一次的例外标记只看小素数，恰好能装进反向的光滑部系数。只剩 $`E_2`$ 或 $`E_2E_1`$ 的差别给出半次与整次。在有符号部分用 Cauchy 开平方，预先把精度加倍即可。

前缀界 $`XL^{-c+\eta}`$ 相减再除以 $`H`$ 得 $`(X/H)L^{-c+\eta}`$，当 $`H=X/L^D`$ 便平白损失 $`D`$ 次。若先在原区间上保留任意精度的 $`XL^{-A}`$，只让它承担这笔损失，而例外项按 $`H/\ell`$ 计数，任意固定 $`D`$ 都能处理。

## 2　带、权和待证的有符号估计

取

```math
 \vartheta=1/2-\varepsilon/8,\quad
 0<\kappa<\min(\delta,\varepsilon/16,(1-2\vartheta)/3),\quad
 w_i=(8c)^{i-1}L^\kappa,\quad cw_i\le L^\vartheta .
```

固定 $`c\ge2`$ 足够大，使 $`\gamma=(\vartheta-\kappa)\log c/\log(8c)>1/2-\varepsilon/2`$。带 $`\mathcal P_i`$ 包含 $`e^{w_i}<p\le e^{cw_i}`$ 的素数，$`V_i=\sum_{\mathcal P_i}1/p=\log c+O(1/w_i)`$，并集记 $`\mathcal P`$。$`f_1=g,f_2=f`$。要漏筛的侧集 $`\mathcal J`$ 在零、一、双 M 型时分别为空、唯一非 M 侧、两侧。精细目标为

```math
 W_i=\sum_{p\le X}\frac{1-|f_i(p)|}{p}
 +1_{i\in\mathcal J}\sum_{p\in\mathcal P}\frac{|f_i(p)|}{p},\qquad
 |C_I|\le L^{o(1)}e^{-W_1-W_2}.\tag{W}
```

下面先把母尺度写作 $`x`$，带也按 $`L=\log x`$ 取。置 $`Z=\exp(L^{1-\kappa}),\ \mathfrak f=\exp(L^\kappa)`$。令 $`s(n)`$ 为全部 $`p\le Z`$ 的素数幂乘积，$`n=s(n)r(n)`$。任选 $`K`$ 个带组成 $`T`$，从每带各取一个素数相乘的集合记 $`A_T`$。于是 $`\sum_{a\in A_T}1/a=\prod_{i\in T}V_i\ll_{K,c}1`$，且 $`\#A_T\le e^{KL^\vartheta}=x^{o(1)}`$。设

```math
 \mathcal F(N)=\sum_{\substack{at=N\\a\in A_T}}\xi(a)\Gamma(t),\quad
 \xi(a)=\prod_{p\mid a}\xi_p,\quad |\xi_p|,|\Gamma|,|G|,|G_0|\le1.
```

只要求 $`r(n)`$ 无平方时 $`G(n)=G_0(s(n))\mu(r(n))`$。先固定 $`A,B`$ 和带参数，再选 $`K`$、常数及门槛，随后对每个 $`1\le|\nu|\le L^B`$、每个 $`I\subset[x/2,3x]`$、每种系数和选带证

```math
 \sum_{n\in I}G(n)\mathcal F(n+\nu)\ll xL^{-A}.\tag{T}
```

### Type I 的逐项卷积

置 $`U_0=x^{1/5},E=x^{1/100},Q=x^{9/20}`$，$`R_Z=1_{P^->Z}`$。用 Rankin 参数 $`1/\log Z`$，光滑部超过 $`E`$ 的整数数目至多

```math
 3xE^{-1/\log Z}\prod_{p\le Z}(1-p^{-1+1/\log Z})^{-1}
 \ll xL e^{-L^\kappa/100}.
```

乘积相对通常 Mertens 积的对数增量 $`\ll\sum_{p\le Z}\log p/(p\log Z)\ll1`$。粗糙部有平方的数 $`\ll x/Z`$。在这些小集合上，$`|\mathcal F(n+\nu)|\le\tau(n+\nu)`$，$`1\le n+\nu\le4x`$。由 $`\tau^j\le\tau_{2^j}`$ 及 $`\sum_{n\le4x}\tau_j(n)\ll_j xL^{j-1}`$，Hölder 后仍省任意次对数。以 $`\mu(r)`$ 权补回非无平方的粗糙部时权为零。

$`\mu_0=\mu1_{\le U_0},e_0=1_{\{1\}}-\mu_0*1`$。写 $`M=\mu_0R_Z,F=\mu R_Z`$，则 $`F*R_Z=1_{\{1\}}`$ 且 $`e_0R_Z=1_{\{1\}}-M*R_Z`$。展开 $`(F-M)*(1_{\{1\}}-M*R_Z)=F-2M+M*M*R_Z`$，移项即得

```math
 F=2M-M*M*R_Z+((\mu-\mu_0)R_Z)*(e_0R_Z).
```

因 $`r>x/(3E)>U_0`$，首项消失。中项把 $`R_Z(v)`$ 写成 $`\sum_{e\mid v,P^+(e)\le Z}\mu(e)`$。$`e>E`$ 强迫原整数有大光滑部，按 $`\tau_5`$ 控制重数后可删。略去总负号，权为

```math
 W'_y=\sum_{sd_1d_2e=y}G_0(s)\mu(d_1)\mu(d_2)\mu(e),
 \quad s,e\le E\text{ 光滑},\quad d_i\le U_0\text{ 粗糙}.
```

故 $`y\le x^{0.42}, |W'_y|\le\tau_4(y)`$，内和为 $`N\in I+\nu,N\equiv\nu\bmod y`$ 上的 $`\mathcal F(N)`$。若 $`(a,y)>1`$ 会有带素数整除 $`\nu`$，故有解时 $`(a,y)=1`$。绝对和至多 $`\sum_a(4x/(ay)+1)\ll x/y`$。

拆 $`y=y_0y_1`$，其中 $`y_0\mid|\nu|^\infty,(y_1,\nu)=1`$。因为 $`(1-2^{-1/2})^{-4}<2^8`$ 和 $`2^{\omega(|\nu|)}\le|\nu|`$，

```math
 \sum_{y_0>Y_0}\frac{\tau_4(y_0)}{y_0}
 \le Y_0^{-1/2}\prod_{p\mid\nu}(1-p^{-1/2})^{-4}
 \le Y_0^{-1/2}L^{8B}.
```

取 $`a_0=2(A+8B+6),Y_0=L^{a_0}`$，乘上 $`xL^4`$ 仍可删。对固定 $`y_0`$ 再分 $`a\equiv u\bmod y_0`$，把 $`ut\equiv\nu\bmod y_0`$ 放入 $`\Gamma`$。此步可用任意有界 $`a`$ 系数。令 $`C_1=\lceil4+3a_0\rceil`$，因 $`\tau_4(y_0)\le Y_0^3`$，剩下的 $`y_1`$ 权至多 $`\tau_{C_1}(y_1)L^{C_1}`$。

核对 H 文引理 21–22 的一致性。诱导至原始导子 $`r\asymp R`$，额外互素条件分配给 $`a,t`$。$`a\asymp Y`$ 时以半整数端点 Perron 分离区间，核质量 $`O(L)`$。两次大筛给每块

```math
 \frac{\sqrt{(R^2+Y)Y(R^2+x/Y)x/Y}}R
 \ll R\sqrt x+\sqrt{xY}+x/\sqrt Y+x/R.
```

因 $`R\le Q,Y\gg\mathfrak f,Y=x^{o(1)}`$，计入分块和诱导模数，绝对和 $`\ll xL^3(R^{-1}+\mathfrak f^{-1/2})`$。移位只进端点与单位特征值。设该导子段在模 $`v`$ 的贡献为 $`\Delta_R(v)`$，逐点 $`\ll xR\tau(v)/\varphi(v)`$。Hölder 把带除数权的和界成 $`(xRL^{O_{C_1}(1)})^{1/3}(xL^3/R)^{2/3}`$，适用到 $`R_1=\mathfrak f^{1/10}`$。更高导子一起用全和减低导子，逐点界多 $`x/v`$，总绝对界为 $`O(xL^4/R_1)`$。故取

```math
 R_0=L^{3(A+C_2(C_1)+2a_0+2)}\le R_1,\qquad
 xY_0^2L^{C_2(C_1)}R_0^{-1/3}\le xL^{-A-2}.
```

这里 $`C_2`$ 是引理 22 的固定指数。小导子 $`r\le R_0<Z`$ 只能整除光滑部分。主项中 $`\sum_{r\mid y_1,(y_1,N\nu)=1}W'_{y_0y_1}/\varphi(y_1)`$ 等于

```math
 \left(\sum_{\substack{v\ {\rm smooth},\,r\mid v\\(v,N\nu)=1}}
 \frac{\sum_{se=y_0v,\ s,e\le E}G_0(s)\mu(e)}{\varphi(v)}\right)
 \left(D(N)^2+O(L^2/Z)\right),
\quad
 D(N)=\sum_{\substack{d\le U_0,\ P^-(d)>Z\\(d,N)=1}}\frac{\mu(d)}{\varphi(d)}.
```

分离欧拉函数的误差只来自 $`d_1,d_2`$ 共有 $`p>Z`$，总计 $`\ll L^2\sum_{p>Z}(p-1)^{-2}`$。光滑括号由 $`\sum_{v\le x}\tau(v)/\varphi(v)\ll L^{O(1)}`$ 控制。引理 23 给 $`D(N)\ll Le^{-L^\kappa/50}`$，吸收 $`Y_0^2R_0^2`$ 和全部对数幂。至此 Type I 闭合。

## 3　Type II 的六步核验

卷积末项给 $`m=sd,\ d,k>U_0`$，其中 $`d,k`$ 粗糙。截掉 $`\tau(k)>L^C`$，用 $`|e_0(k)|\le\tau(k)`$ 和 Cauchy，代价

```math
 \ll L^{-C}\sum_{n\in I}\tau(n)^3\tau(n+\nu)\ll xL^{33-C}.
```

取 $`C>A+36`$。用宽 $`L^{-P}`$ 的光滑概率核卷积 $`1_{I/x}`$，即使两端重叠也只改 $`O(xL^{-P}+1)`$ 点。权至多 $`\tau(n)^2\tau(n+\nu)`$，Hölder 指数 $`2,4,4`$ 给 $`O(xL^{-P/2+(255+15)/4})`$。取 $`P>2A+144`$。先只留与光滑支撑相交的二进盒，再作 Mellin 反演。对数坐标下前两阶导数的积分范数为 $`O(1),O(L^P)`$，变换由 $`\min(1,1/|v|,L^P/v^2)`$ 的常数倍控制。截至 $`|v|\le L^{2P}`$，尾误差 $`\ll xL^{-P+33}`$，保留质量 $`O_P(\log L)`$。

有 $`O(L^2)`$ 盒。写 $`m\asymp M,k\asymp N,X'=MN\asymp x`$，两边均 $`\ge x^{1/6}`$。系数在盒外为零，盒内为

```math
 \alpha_m=m^{iv}G_0(s(m))1_{s(m)\le E}\mu(r(m))1_{r(m)>U_0},
 \quad\beta_k=k^{iv}e_0(k)R_Z(k)1_{\tau(k)\le L^C}.
```

每盒要证 $`\sum_t\Gamma(t)\sum_a\xi(a)\sum_{mk+\nu=at}\alpha_m\beta_k\ll xL^{-D_*}`$，取 $`D_*>A+5`$。以下把入选带重新编号，仍保留原来的 $`\mathfrak f`$。

### 第一步　消掉余因子，分开共有素数

用光滑二进分割 $`\psi_a=\psi_0(a/Y)`$，支撑 $`1\le a/Y\le4`$。设 $`V=\prod V_i`$。对 $`t`$ 作 Cauchy，平方后代价 $`O(X'/Y)`$，另一个因子为

```math
 Q_Y^\xi=V^{-2}\sum_{a,b}\xi(a)\overline{\xi(b)}\psi_a\psi_b
 \sum_{(mk+\nu)/a=(rs+\nu)/b\in\mathbb N}\alpha_m\overline{\alpha_r}\beta_k\overline{\beta_s}.
```

因 $`Y`$ 只有 $`O(L)`$ 档，目标取 $`X'Y L^{-2D_*-5}`$。固定 $`a`$，$`\tau^2\le\tau_4`$，四因子中删最大一个，余积 $`d\ll (X')^{3/4}`$。$`d\mid at-\nu`$ 迫使 $`(a,d)=1`$，故

```math
 \sum_{t\ll X'/Y,\,at>\nu}\tau(at-\nu)^2
 \ll\sum_d\tau_3(d)(X'/(Yd)+1)\ll (X'/Y)L^3.
```

共有素数的对数 $`\ll Y^2\sum_{p>\mathfrak f}p^{-2}\ll Y^2/\mathfrak f`$，先用上式和 Cauchy 删掉。剩下的 $`(a,b)=1`$ 才保证

```math
 t_0=bmk-ars=\nu(a-b)
 \iff (mk+\nu)/a=(rs+\nu)/b\in\mathbb N .
```

例如 $`a=b=5,mk=rs=6,\nu=1`$ 时只有左边成立。

取 $`\psi_1`$ 为偶光滑紧支撑函数，在 $`[-4,4]`$ 上等于 1。令 $`\mathcal M_1`$ 为分母 $`\le L^{A_0}`$ 的既约分数半径 $`2L^{A_0}/Y`$ 的弧并，定义

```math
 \mathcal M_\nu=\{\theta:-\nu\theta\in\mathcal M_1\},\quad
 H_\nu=\psi_1(-t_0/(\nu Y))\int_{\mathcal M_\nu}e(\theta(t_0-\nu(a-b)))\,d\theta .
```

以 $`H_\nu`$ 替换原条件并恢复全部 $`a,b`$ 得主弧和。记 $`\mathcal D(a,b)`$ 为内和乘 $`\psi_a\psi_b`$，核换为原指示减 $`H_\nu`$。比较核要求 $`|t_0|\ll|\nu|Y`$，每个 $`mk`$ 留 $`O(1+|\nu|)`$ 个 $`rs`$，反向亦然。用 $`2\tau(u)\tau(v)\le\tau(u)^2+\tau(v)^2`$ 和 $`|H_\nu|\ll L^{3A_0}/Y`$，得 $`\sum|\mathcal D|\ll X'YL^{2C+3+3A_0+B}`$，恢复共有素数的误差再乘 $`\mathfrak f^{-1}`$。

当 $`t_0=0`$ 时 $`mk=au,rs=bu`$，由 $`\tau(au)\le2^K\tau(u)`$ 得比较项 $`\ll X'L^{2C+3+3A_0}`$。仅在算术配对与原和互换时各扣一次，矩核内保留零项。其余 $`0<|t_0|<Z`$，任取带素数积 $`D_1`$，列 $`P=(D_1bm,s)^t,Q'=(D_1ar,k)^t`$ 都原始。若素数同时整除 $`D_1bm,s`$，由粗糙性它超过 $`Z`$，只能整除 $`m`$，继而整除 $`t_0`$，矛盾。另一列同理。

### 第二步　任意圆盘系数

独立取 $`\sigma_p=\pm\xi_p/|\xi_p|`$，概率 $`(1\pm|\xi_p|)/2`$，零时用方向 1。故 $`\mathbb E\sigma_p=\xi_p`$。互素时 $`\mathbb E\sigma(a)\overline{\sigma(b)}=\xi(a)\overline{\xi(b)}`$。若有公共素数会把 $`|\xi_p|^2`$ 误作 1，这就是上一步的必要性。

取 $`J=\lfloor L^\kappa\rfloor,R=\lceil L^{\vartheta+2\kappa}\rceil`$。列表 $`G`$ 每带含 $`J+1`$ 个不同素数，乘积 $`\pi_G`$。相邻列表每带交集大小 $`J`$，公共积 $`D_1\in[d_0,2d_0)`$，故 $`\pi_G=D_1b,\pi_{G'}=D_1a`$。状态为 $`\pi_G\mid P_1`$ 的原始列和列表，位置盒为 $`[d_0YM,16d_0YM]\times[N,2N]`$。边核在 $`D_1\mid\det(P,Q')`$ 时取

```math
 \mathcal K=\prod_i[V_i(J+1)]^{-1}\frac{d_0}{D_1}
 \psi_a\psi_b(1_{t_0=\nu(a-b)}-H_\nu),\quad t_0=\det(P,Q')/D_1,
```

其余为零。内积权 $`C_*^2=\prod_i (J+1)!V_i^{-J-1}`$。端点放 $`F_\sigma(P,G)=\overline{\sigma(\pi_G)}\alpha_{P_1/\pi_G}\overline{\beta_{P_2}}`$。相乘后公共积相位模方为 1，恰还原 $`\sigma(a)\overline{\sigma(b)}`$。由多项式展开 $`C_*^2\sum_G1/\pi_G\le1`$，计数首坐标倍数得到 $`\|F_\sigma\|_*^2\ll d_0YX'L^{2C}`$。

### 第三步　把移位精确消去

取根 $`P=(u,v)^t`$，补成 $`g=((u,c'),(v,d'))\in SL_2(\mathbb Z)`$，这里两对为两行，$`0\le c'<u`$。令 $`r_0=c'/u,E_\nu=\operatorname{diag}(1,-\nu),\tau_z=z_1-\nu r_0z_2`$。$`g^{-1}Q'`$ 第二坐标是 $`\det(P,Q')`$。故当其被 $`\nu`$ 整除时，原始列唯一写作 $`Q'=gE_\nu z`$，其中 $`z`$ 原始且 $`(z_1,\nu)=1`$。若 $`g^{-1}Q''=(a',b')^t`$，则 $`\det(gE_\nu z,Q'')\equiv z_1 b'\pmod\nu`$，下一条非零边也留在同一像内。直接乘得

```math
 gE_\nu z=(u\tau_z,v\tau_z-\nu z_2/u)^t,\quad
 \det(gE_\nu z,gE_\nu z')=-\nu\det(z,z').
```

$`\mathcal M_\nu`$ 平移 $`1/\nu`$ 不变，傅里叶系数只支撑在 $`\nu`$ 的倍数。因 $`(D_1,\nu)=1`$，整除条件保持，$`t_0=-\nu t'`$，原式变 $`t'=b-a`$，截口变 $`\psi_1(t'/Y)`$，圆周变量换为 $`-\nu\theta`$ 保测度，比较相位变成 $`e(\theta'(t'-b+a))`$。恢复 H 文 (4.1) 的同一核。模带素数 $`p`$ 时，$`p\mid(gE_\nu z)_1`$ 等价于 $`[z]_p=\ker(u,-\nu c')`$。非零行经此变换仍均匀，每条核线对应 $`p-1`$ 行，每行有 $`p`$ 种补全，共 $`p(p-1)`$ 个矩阵，比例 $`1/(p+1)`$。

### 第四步　从整数根到实根

用 $`u=d_0YMs_1,v=Nt_1,c'=ur_0,d'=vr_0+1/u`$，实根盒 $`[1,16]\times[1,2]\times[0,1)`$。只留 $`gE_\nu z`$ 在位置盒内的点，则 $`\tau_z`$ 和任意两点的比值落在 $`[1/16,16]`$。边上 $`|\det(z,z')|\ll d_0Y`$。由

```math
 z'_2/\tau_{z'}-z_2/\tau_z=\det(z,z')/(\tau_z\tau_{z'})
```

从 $`e_1`$ 走 $`2R`$ 步得 $`|z_2|\ll Rd_0Y`$，再由 $`z_1=\tau_z+\nu r_0z_2`$ 得 $`|z|\ll(1+|\nu|)Rd_0Y`$。

在每个位置取 $`\det(z,w)=1`$，测试参数为 $`\tau_w/\tau_z\bmod1`$。确因 $`gE_\nu w+\nu(c_{Q'},d_{Q'})^t`$ 是 $`Q'`$ 的整数倍，其中第二列把 $`Q'`$ 补成行列式 1。取第一坐标除以 $`Q'_1`$ 即得。H 文 §4 的好态测试逐项如下。

1. 删去每带一个素数所得积 $`D_1\asymp d_0`$，须对所有 $`1\le l\le Y^{1/5}`$ 有 $`\|lD_1r'\|_{\mathbb T}>Y^{-7/10}`$。失败测度至多 $`2(J+1)^K Y^{-1/2}`$。
2. 任取非空带集 $`I_0`$，最大指标为 $`i_*`$。外带按 $`1/(pV_i)`$ 抽取一素数相乘为 $`T_f`$。内带除最大带外各抽一素数，乘积记 $`Z_1`$。对所有不同的 $`D_1Z_1,D_2Z_2`$ 要求 $`\|(D_1Z_1-D_2Z_2)T_fr'\|_{\mathbb T}\ge100e^{-w_{i_*}}`$，容许失败的外带权至多 $`e^{-w_{i_*}/4}`$。候选积个数的对数 $`\le K\log(J+1)+cw_{i_*}/(8c-1)\le w_{i_*}/6`$。故失败权的均值至多 $`200e^{-2w_{i_*}/3}`$，Markov 后测度至多 $`200e^{-5w_{i_*}/12}`$。

总坏测度 $`\ll_K\mathfrak f^{-1/3}`$。路径每个素数出现多次时要求同一条射影线，否则舍弃。不同素数积 $`S`$ 满足 $`\log S\le K(J+1+2R)L^\vartheta\ll L^{2\vartheta+2\kappa}`$。每步粗数全部位置和列表，含归一化的绝对路径质量对数为

```math
 O_K(R\log((2+|\nu|)Rd_0Y)+R(J+1)(L^\vartheta+\log(J+1)))
 \ll L^{2\vartheta+3\kappa}+R\log L=o(L).
```

令 $`V_0=d_0YX'`$。H 文引理 35 对指定线的至多 $`S^2`$ 个矩阵类求和，体积 $`v_0`$ 的子盒根数为 $`V_0v_0\prod_{p\mid S}(p+1)^{-1}/\zeta(2)+O(V_0S^4x^{-1/600})`$。位置边界为 $`s_1\tau_z=1,16`$ 或 $`t_1\tau_z-\nu z_2/(V_0s_1)=1,2`$，主偏导至少 $`1/16`$，其余 $`\ll(1+|\nu|)|z|`$。测试参数导数 $`-\nu/\tau_z^2`$，单调且变化量 $`O(|\nu|)`$，所涉乘子数目及大小均为 $`x^{o(1)}`$。故用边长 $`x^{-1/3600}`$ 的网格，穿边界体积 $`x^{-1/3600+o(1)}`$，总相对误差

```math
 x^{-1/600+1/1200+o(1)}+x^{-1/3600+o(1)}\ll x^{-1/4000}.
```

令 $`\mathcal A`$ 为两端限好态的核，$`M_R^{(G)}`$ 为实根处每素数独立均匀抽一射影线后，保留符合线条件的状态，从 $`(e_1,G)`$ 起步、交替用核和伴随、走 $`2R`$ 步回原状态的期望权，含 $`C_*^2`$。上式说明

```math
 C_*^2\operatorname{tr}((\mathcal A\mathcal A^*)^R)
 =\frac{V_0}{\zeta(2)}\iiint\sum_G M_R^{(G)}+O(V_0x^{-1/4000}).
```

只走一步，把坏端移到根，$`-\nu r_0`$ 保测度。原项固定 $`z_2`$，比较项有 $`O(Y)`$ 个 $`z_2`$ 各重 $`\ll L^{3A_0}/Y`$，每个最多 16 个 $`z_1`$。初始列表总权至多 1，删除是平均，新素数质量 $`\sum 1/(V_i(p+1))\le1`$。故坏边绝对总权 $`\ll V_0(L^{3A_0}\mathfrak f^{-1/3}+x^{-1/4000})`$。

### 第五步　矩界怎样回到原配对

这里用 H 文引理 25–27 及 (5.3)–(5.6) 的压缩算子范数界。每个未列出的素数有一个射影线函数空间，分常数与正交补。固定初始列表的向量在常数扇区，范数平方 $`C_*^2\prod_{p\in G}(p+1)^{-1}`$，求和至多 1。每步至多让 $`K`$ 个新坐标离开常数扇区。矩写成走 $`R`$ 步后的范数平方，故可压缩到最多 $`KR`$ 个非常数坐标。把同一个算子范数界分别用于各初始向量后相加，得到

```math
 \left(\sum_G M_R^{(G)}\right)^{1/(2R)}
 \ll L^{\vartheta-A_0}+\sqrt{R(J+1)^{-K}}
 +L^{K+3A_0+1}\mathfrak f^{-1/20}.
```

不能只靠向量和的矩界来断言对角和有界。取 $`E_*>2D_*+2C+B+12,\ A_0>E_*+2,\ K\ge(2E_*+2)/\kappa`$。因 $`R\le L,\mathfrak f\ge L^{4K+1}`$ 最终成立，中项 $`\ll L^{-E_*-1/2}`$。$`R\log L=o(L)`$，上一段的迹于是 $`\ll V_0L^{-2RE_*}`$。

按 $`P_2/P_1`$ 以宽度 $`1/(d_0YM^2)`$ 分格。边上斜率差为 $`|\det(P,Q')|/(P_1Q'_1)`$，故相交格数 $`O(1+|\nu|)`$。格内相对固定原始列的行列式有 $`O(d_0Y)`$ 种，同值的解相差该列整数倍，盒内只容 $`O(1)`$ 个。首坐标至多 $`O(L)`$ 个不同素因子，因此格内状态数 $`n_j\ll d_0Y L^{O(KJ)}`$，而 $`\log(d_0Y)/R\ll L^{-\kappa}`$，开 $`2R`$ 次根有界。

记 $`f_j`$ 为 $`F_\sigma`$ 限在第 $`j`$ 格，$`h_j`$ 为限在可相邻的全部格，$`t_j`$ 为 $`(\mathcal A\mathcal A^*)^R`$ 在该格的对角和。正半定矩阵的最大特征值至多迹，谱 Hölder 给

```math
 |\langle f_j,\mathcal A h_j\rangle_*|
 \le\|h_j\|_*\|f_j\|_*^{1-1/R}
 (C_*^2t_j n_j L^{2C})^{1/(2R)} .
```

再按 $`2,2R/(R-1),2R`$ 求和，$`\sum_j\|h_j\|_*^2\ll L^B\|F_\sigma\|_*^2`$，故配对 $`\ll V_0L^{2C+B/2-E_*}`$。去投影代价为坏边总权乘 $`L^{2C}`$。除 $`d_0`$ 再求和，单边系数为

```math
 \frac{C_*^2}{D_1}\prod_i\frac1{V_i(J+1)}
 =\frac1{D_1}\prod_i J! V_i^{-J-2}.
```

提出 $`V^{-2}`$ 后，恰为各带独立按 $`1/(pV_i)`$ 有序抽 $`J`$ 次，$`J!`$ 消去无序排列。重复或碰到 $`a,b`$ 的概率 $`\ll_K(J+1)^2/\mathfrak f`$。按第一步的绝对和恢复，补回零行列式误差，取相位期望。共 $`O(L)`$ 个 $`d_0`$，故次弧部分 $`\ll X'Y L^{-2D_*-5}`$。

### 第六步　主弧重标度

$`\mathcal M_\nu`$ 至多 $`O(L^{B+2A_0})`$ 条弧，分母 $`q\le|\nu|L^{A_0}`$，半径 $`2L^{A_0}/(|\nu|Y)`$，由分数间距可知互斥。写 $`\theta=j/q+\lambda'/Y`$。$`a,b,k,s`$ 是单位，拆 $`m=s_0m_1,r=s'_0r_1`$，其中 $`s_0,s'_0\mid q^\infty`$，余下为单位。固定两光滑部后有理相位是六个单位群上的函数，特征展开总质量 $`\le q^6`$。

令 $`w=bmk/(YX'),w'=ars/(YX')`$，都在 $`[1,16]`$。去掉 $`e(\nu\lambda'(b-a)/Y)`$，余核为 $`\Phi(X'(w-w'))`$，$`\Phi(u)=\psi_1(-u/\nu)e(\lambda'u)`$。写 $`z=\log w',\zeta=X'\log(w/w')`$，再给 $`w,w'`$ 乘在 $`[1,16]`$ 恒为 1 的光滑紧支撑截口。$`\zeta`$ 支撑可能长达 $`O(|\nu|)`$，改用 $`\eta=\zeta/|\nu|`$ 后，$`X'e^z(e^{|\nu|\eta/X'}-1)/|\nu|`$ 在固定支撑上各阶导数有界。因 $`|\nu\lambda'|\le2L^{A_0}`$，每次求导最多付 $`O(L^{A_0})`$。故

```math
 \Phi(X'(w-w'))=\frac1{X'}\iint F(t/X',s)w^{it}(w')^{i(s-t)}\,dt\,ds,
```
```math
 |F(v,s)|\ll_j|\nu|(1+|\nu v|L^{-A_0})^{-j}(1+|s|L^{-A_0})^{-j}.
```

前因子被 $`\lambda'`$ 积分长度中的 $`1/|\nu|`$ 抵消。把 $`b,m,k`$ 三个多项式依次记为

```math
 B_{\lambda'}(t)=\frac1{VY}\sum_b\overline{\xi(b)}\psi_b e(\nu\lambda'b/Y)\chi_b(b)b^{it},
```
```math
 M_{s_0}(t)=\frac1M\sum_{\substack{s_0\mid m\\(m/s_0,q)=1}}\alpha_m\chi_m(m/s_0)m^{it},
 \qquad N_\beta(t)=\frac1N\sum_k\beta_k\chi_k(k)k^{it}.
```

另一组三式换 $`a,r,s`$ 并共轭原系数、换特征及 $`\lambda'`$ 符号。两组还原尺度 $`(YX')^2/(X'Y)=YX'`$。$`|B_{\lambda'}|\ll1`$。乘积 $`M_{s_0}N_\beta`$ 在 $`n`$ 处系数 $`\ll L^C\tau(n/s_0)1_{s_0\mid n}/X'`$，故长 $`T_0`$ 的任意区间上平方积分 $`\ll L^{2C+3}(1+T_0/X')/s_0`$。Cauchy 后对 $`t/X',s`$ 分二进壳，利用上式任意阶衰减，删去 $`|s|>L^{A_0+1}`$ 或 $`|t|>X'L^{A_0+1}`$ 的尾部。

内区需三式乘积在 $`|t|\le2X'L^{A_0+1}`$ 上平方积分 $`\ll L^{-2A_\dagger}/s_0`$。对 $`y\psi_0(y)e(\nu\lambda'y)`$ 作 Mellin 反演，质量 $`\ll L^{2A_0}`$。抽一个带的素数，其他带倒数质量归一后至多 1。分 $`O(L)`$ 段 $`[P,2P)`$，剩下 $`P_s(t+u)=P^{-1}\sum v_p\chi_b(p)p^{i(t+u)}`$，$`|v_p|\le1`$。

- $`|P_s|\le L^{-A_s}`$ 处直接用平方积分，得 $`L^{-2A_s+2C+4+A_0}/s_0`$。
- 其余处 H 文引理 34 给相交单位区间上 $`\sup|N_\beta|^2`$ 之和 $`\ll L^{2C+1}`$，对任意 Mellin 平移 $`u`$ 一致。写 $`s(m)=s_0s_1`$，粗糙变量 $`d>U_0`$ 所在块母长 $`\ge U_0/2`$。引理 30 取长度指数 $`1/6`$、模数指数 $`B+A_0+1`$、高度 $`x^3\ge |v+t|`$，得到 $`|M_{s_0}|\ll L^{-A'}\sum_{s_1\ {\rm smooth}}1/(s_0s_1)\ll L^{1-A'}/s_0`$，故此处 $`\ll L^{2C+3-2A'}/s_0^2`$。

Minkowski 在范数上付 $`O(L^{2A_0+1})`$。两光滑部相加用 $`\sum_{s_0\mid q^\infty}s_0^{-1/2}\le\tau(q)^2`$，两边合付 $`O(q^2)`$。先令 $`2A_\dagger>2D_*+6+4A_0+B+8(B+A_0)`$，再选 $`A_s,A'`$ 足够大。引理 34 所需 $`2P\ge L^{C_\flat}`$ 因标准起点自动满足。主弧合格，(T) 证毕。

## 4　把有符号和与筛合上

### 非单位类如何拆

被标记侧 $`N=at\equiv b'\bmod\ell`$。带素数超过 $`\ell`$，故

```math
 1_{at\equiv b'}=\sum_{u\in(\mathbb Z/\ell)^\times}1_{ut\equiv b'}
 \frac1{\varphi(\ell)}\sum_{\chi\bmod\ell}\chi(a)\overline{\chi(u)} .
```

把第一项塞入 $`\Gamma(t)`$，把 $`\chi(p)`$ 乘进 $`\xi_p`$。总代价 $`\varphi(\ell)\le L^B`$。从未除以 $`t`$ 或 $`b'`$。

令 $`\omega_i(N)`$ 数第 $`i`$ 带整除 $`N`$ 的不同素数，$`T^-`$ 为 $`\max T`$ 前未入选的带。首 $`K`$ 个命中恰为 $`T`$ 时，每带有 $`\omega_i(N)`$ 种选法。无主动素数平方时

```math
 f(N)1_{\text{首 }K\text{ 个命中为 }T}
 =\sum_{\substack{at=N\\a\in A_T}}f(a)f(t)
 \prod_{i\in T}\frac1{1+\omega_i(t)}\prod_{j\in T^-}1_{\omega_j(t)=0}.
```

因为 $`1+\omega_i(t)=\omega_i(N)`$ 且 $`(a,t)=1`$。有平方时分母只增，权绝对和至多 1，全部坏点代价 $`\ll X(1+U)^K/\mathfrak f`$。若 $`g`$ 为 M 型，$`\kappa<\delta`$ 保证粗糙无平方部分正好给 $`\mu`$，用 (T) 压掉 $`N=n+h`$ 典型项。若 $`f`$ 亦为 M 型，反向用 $`I+h,b_0+h,-h`$，把 $`N`$ 例外标记乘进 $`G_0(s(N))`$。若仅第二侧为 M 型，直接反向开始。两向同用 $`K`$。取 $`A>2B+D+8`$，覆盖 AP、模式数和归一化，余项 $`O(L^{-5})`$。

### 偶数阶加权 Bonferroni

每个须漏筛的侧容许至多 $`K-1`$ 个带，其余强制空。置 $`P_0=L^{2B+2D+20},P_1=X^{1/U^2},m=2\lceil50U\rceil`$。所有带最终都在 $`(P_0,P_1]`$。此处 $`p\nmid h\ell`$，进度参数上两个禁类不同。先丢任一侧有 $`p^2`$ 的点，代价 $`\ll1/P_0+\ell P_1/H`$。强制空带设 $`d_{ip}=1`$，其他取 $`1-|f_i(p)|`$。未丢的点逐项由

```math
 \prod_p(1-x_p),\qquad x_p=d_{1p}1_{p\mid n}+d_{2p}1_{p\mid n+h}\in[0,1]
```

控制。右边非负，故可放回所有点。独立取概率 $`x_p`$ 的事件。恰发生 $`k>0`$ 个时，截到 $`m`$ 阶的交错和等于 $`(-1)^m\binom{k-1}m\ge0`$；$`k=0`$ 时等于 1。取期望得偶阶上界，下一奇阶为下界。

每个交集选定不同素数和各自一个禁类，CRT 计数 $`H/(\ell\prod p)+O(1)`$。归一化后把变量换成 $`a_p=(d_{1p}+d_{2p})/p`$，总计数误差至多 $`(\ell/H)(m+1)(2P_1)^m=X^{-1+o(1)}`$。偶截断与全积之差不超过下一阶对称和

```math
 \frac{(\sum a_p)^{m+1}}{(m+1)!}\le
 \left(\frac{e(2U+O(1))}{m+1}\right)^{m+1}\ll L^{-10}.
```

两端舍去 $`O(\log U)`$ 倒数质量，豁免带损失 $`O_{K,c}(1)`$。因此 $`\prod(1-a_p)\le e^{-\sum a_p}\le U^{O(1)}e^{-W_1-W_2}`$。枚举豁免集只乘 $`(1+U)^{O(K)}`$，又 $`W_1+W_2\le2U+O(1)`$，余项可吸收，证明 (W)。强制空带每个素数贡献 $`(1-|f_i(p)|+|f_i(p)|)/p=1/p`$，没有重复收费。带数 $`(\vartheta-\kappa)U/\log(8c)+O_c(1)`$，倒数质量为 $`\gamma U+O_c(1)`$，推出 (M)。若混合侧 $`|f(p)|=t`$，则 $`W_2=(1-t+t\gamma)U+O(1)`$。

前缀保留 $`x\ge X/(2L^{B+6})`$ 的二进块，以下平凡代价 $`O(L^{-6})`$。大块用 $`B+1`$ 和 $`\kappa<\delta'<\delta`$，保留原定方向。$`\log x=L+O_B(U)`$，同指标带的对数端点同比变化 $`1+O_B(U/L)`$，Mertens 给每带对称差质量 $`O_{B,c}(U/L+L^{-\kappa})`$。带数最多差一，$`W_i`$ 总差 $`O(1)`$，按 $`x/X`$ 加权即可。

### 只用 L 文再验一遍

取 $`g=f=\mu,h=\ell=1`$，第一节参数加 $`\zeta=(1+b)/2`$。取推论 7.4 的精度 $`D+4`$。式 (7.9) 中 $`n`$ 典型项在 $`I+1\subset[X,3X]`$ 用反射版权 1，$`n`$ 例外而 $`n+1`$ 典型项在 $`I`$ 用正向版，权为 (7.8) 的 $`E(s_n)`$。双例外总共命中至多 $`6k-2`$ 带。对每个容许集 $`S`$，固定母尺度在两个端点相减 (4.8)，得到 $`H\prod_{p\text{ 在其余带}}(1-2/p)+O(XL^{-D-4})`$。故

```math
 |S_I|\ll H2^{-2B_0}B_0^{6k-2}+XL^{-D-3}.
```

因 $`2(b-a)=1-\varepsilon/2`$，除以 $`H`$ 即得 $`O(L^{-1+\varepsilon})`$。这里没有用到移动版 (T)。

## 5　一般函数与相位的排雷手记

设 $`Q_X=(\log(2X^2))^{1/125}`$，

```math
 M_*=\inf_{\substack{q\le Q_X,\ \chi\bmod q\\ |t|\le X^2}}
 \sum_{p\le X/2}\frac{1-\Re(g(p)\overline{\chi(p)}p^{-it})}{p},
 \qquad T=\min(L^{1/A},e^{M_*/40}).
```

伴随稿定理 1.1 给绝对 $`A\ge1000,\lambda_0>0`$。前缀 $`1\le h\le T^{1/100}`$，除以 $`X`$ 时所有模数上 $`O(T^{-\lambda_0})`$，乘 $`\ell/X`$ 时 $`\ell\le T^{\lambda_0/4}`$ 上 $`O(T^{-\lambda_0/2})`$。因为 $`T^{-b}`$ 是 $`L^{-b/A}`$ 和 $`e^{-bM_*/40}`$ 的最大值，所以 $`M_*=mU`$ 的后一种保证指数为 $`(\lambda_0/2)\min(1/A,m/40)`$。对 $`[X,X+H]`$ 需把模数和高度上限放宽至 $`(\log(8X^2))^{1/125},4X^2`$，素数仍截 $`X/2`$，给两个端点共同的下界。在 $`X+H`$ 与 $`X`$ 相减，再补可能的整数左端点，付 $`X/H`$ 与 $`O(\ell/H)`$。这条一般界不能直接改成任意 $`L^B`$ 的移动范围。

**为什么不能照搬粗糙卷积。** 对 $`p>Z`$，$`((z^\Omega R_Z)*R_Z)(p)=1+z`$，通常非零。换卷积逆元会失去 Type I 的自由计数变量。主弧中 $`z=1`$ 已有粗糙计数主项，连续性也排除了跨全频的一致任意次消号。若第二函数在所有带素数上取零，典型项可以全部消失，剩下的单漏集仍须另证消号。

### 两个标量完全相同

取 $`h=\ell=1`$，记前缀绝对平均对第二函数的上确界为 $`S_X(g)`$。非负 $`g`$ 用 $`q=1,t=0`$ 逐项极小，$`M_*=\sum_{p\le X/2}(1-g(p))/p`$；用 $`f=1`$ 逐项极大，$`S_X(g)=X^{-1}\sum g(n)`$。对 $`\log z\asymp L^\sigma,0<\sigma<1`$，第四节偶、奇截断同时用到所有 $`p\le z`$ 的单禁类，因 $`z^{O(U)}=X^{o(1)}`$，得 $`S_X(R_z)\sim e^{-\gamma_E}/\log z`$。结合 (W)，幅度缺损 $`\sigma U+o(U)`$ 的最坏类指数正是 $`\sigma`$。

置 $`y=e^{L^{1-\sigma}}`$，$`F(p)=1_{p\le y}`$。$`G`$ 从不超过 $`X/2`$ 的最大素数向下填 1，最后一个素数 $`z`$ 填恰好所需的分数，使 $`\sum G(p)/p=\sum_{p\le y}1/p`$，其余全零。均完全积性延拓。两者在 $`X/2`$ 以上同为零，故截至 $`X`$ 的素数幅度和与截至 $`X/2`$ 的距离都逐尺度完全相等。Mertens 给 $`\log\log z=\sigma U+O(1)`$。取 $`a=1/\log y`$，

```math
 S_X(F)\le X^{-a}\prod_{p\le y}(1-p^{-1+a})^{-1}
 \ll L^{1-\sigma}e^{-L^\sigma}.
```

这只是一侧上界。$`G`$ 与 $`R_z`$ 的总和差绝对值至多 $`\pi(X)+X/z=o(X/\log z)`$，故 $`S_X(G)=L^{-\sigma+o(1)}`$。两标量决定不了逐函数的真实指数。

### 导子恰过截口

先补一条技术核验。令 $`Y=e^{L^{3/4}}`$。任意固定 $`C_0`$，模 $`q\le L^{C_0}`$，$`|t|\le X^2`$，若特征非主或 $`|t|\ge2U`$，则

```math
 \sum_{Y<p\le X/2}\chi(p)p^{it}/p=O_{C_0}(1).
```

$`|t|\le2L^8`$ 时用 Siegel–Walfisz 的任意次对数精度再分部求和，主特征积分 $`\int_{\log Y}^{\log(X/2)}e^{itv}dv/v\ll1/(|t|\log Y)`$。更高时用 H 文引理 29 证明中的无零圆盘，取高度参数 $`2X^2`$，宽 $`a\asymp L^{-2/3}U^{-1/3}`$，圆心 $`1+a/4+i\tau`$，半径 $`a/2`$，$`11\le|\tau|\le3X^2`$。其内 $`|\log L(s,\chi)|\ll U`$，Cauchy 估计给实部 $`1-a/8`$ 至 $`1+1/\log u`$ 间 $`|L'/L|\ll L^2`$。对 $`Y\le u\le X`$，半整数端点用高度 $`L^8`$ 的 Perron 公式于 $`-L'/L(s-it,\chi)`$。近端逐点误差 $`\ll\log(2u)\min(1,u/(L^8|n-u|))`$，远端按绝对收敛求和，合计 $`\ll uL^{-6}`$。移至 $`1-a/8`$，两横边同阶，竖边 $`\ll u^{1-a/8}L^2\log L`$，因 $`a\log u\gg L^{1/12}U^{-1/3}`$，总计 $`\ll uL^{-4}`$。去掉素数幂再分部求和即得。这样做允许乘积模数超过原 Lean 接口上限。

取 $`Q_X<r\le2Q_X`$ 的素数，$`\psi_r=(\cdot/r)`$。任意 $`q\le Q_X`$，$`\psi_r\bar\chi`$ 模 $`rq`$ 非主。上式得 $`M_*\ge U/4-O(1)`$，但

```math
 \frac1X\sum_{n\le X}\psi_r(n)\psi_r(n+1)=-1/r+O(r/X).
```

模 $`r`$ 删 $`n=-1`$，$`n/(n+1)`$ 恰遍历除 1 外的剩余类，且与 $`n(n+1)`$ 的符号相同。若要求处处单位模，两个函数在 $`r`$ 各填独立均匀单位相位并完全积性延拓。正整数幂期望为零，故总和期望还原旧值，存在一次实现达到其模。距离变化至多 $`1/r`$。这个距离截口下统一指数最多 $`1/125`$。

### 从零频到 Liouville

$`z=e(\alpha),d=1-\cos(2\pi\alpha)`$。Dirichlet 级数提出 $`\zeta(s)^z`$ 后，余积在 $`\Re s\ge3/4`$ 的局部因子 $`1+O(p^{-2\Re s})`$ 一致可乘。Selberg–Delange 得

```math
 X^{-1}\sum_{n\le X}z^{\Omega(n)}
 =L^{z-1}\left(\frac1{\Gamma(z)}
 \prod_p\frac{(1-1/p)^z}{1-z/p}+O(L^{-1})\right).
```

单位圆上仅 $`z=-1`$ 的系数为零，靠近该点保留加性误差。固定 $`0<\alpha<1/2`$ 的模渐近为 $`|C(z)|L^{-d}`$，$`C(z)`$ 表示括号主系数。$`\alpha=t_0/\sqrt U`$ 且 $`t_0`$ 有界时趋近 $`e^{-2\pi^2t_0^2}`$，故小频不能一致 $`o(1)`$。$`z=-1`$ 的单点由平方卷积与素数定理省任意次对数。固定 $`0<z<1`$ 同一公式给 $`1-z`$ 指数。

记 $`S=\sum_{p\le X/2}1/p`$。平凡扭曲给 $`M_*\le dS`$。非主或 $`|t|\ge2U`$ 用上节远带得 $`U/4-O(1)`$。主特征 $`L^{-1/2}\le |t|<2U`$ 用 $`e^{\sqrt L}<p\le X/2`$，积分 $`O(1/(|t|\sqrt L))`$，得 $`U/2-O(1)`$。更小高度且 $`d\le1/8`$ 时，$`p\mid q`$ 有 $`|t|\log p=o(1)`$，删去相关只会增加距离。保留全部素数的距离增量为

```math
 \Re z\sum(1-\cos(t\log p))/p-\Im z\sum\sin(t\log p)/p.
```

第一项非负，第二个和经素数定理化为有界正弦积分，误差由 $`\int_2^\infty e^{-c\sqrt{\log u}}du/u`$ 控制。故 $`M_*=dS+O(|\sin(2\pi\alpha)|)`$，过渡尺度下趋近 $`2\pi^2t_0^2`$。若 $`d>1/8`$，用 $`e^{L^{1/8}}<p\le e^{L^{1/4}}`$，分子至少 $`d-O(L^{-1/4})`$。

令 $`\Theta(\alpha)`$ 为 $`S_X(z^\Omega)\ll_{\alpha,\eta} L^{-\theta+\eta}`$ 对所有 $`\eta>0`$ 成立的 $`\theta`$ 的上确界。固定内点有 $`M_*\ge\alpha^2U/16`$，用一般前缀界的未乘模数版。反向用第二函数 1 和下一节单点隔离，故

```math
 \lambda_0\min(1/A,\alpha^2/640)\le\Theta(\alpha)\le\min(d,1).
```

$`d\le1/8`$ 可把左侧 $`\alpha^2/640`$ 提到 $`d/40`$。$`\Theta(0)=0`$，$`1/2\le\Theta(1/2)\le1`$。这组界没有确定全部最优值，也不否定固定共轭相位配对的局部极限定理。

## 6　下界与四堵移动参数墙

**隔离原则。** 每个入选 $`n`$ 取一个只整除该点 $`n+h`$ 的素数 $`p`$。写 $`n+h=p^a m`$，在未选素数上固定完全积性单位基线。$`m`$ 不含任何已选素数。若 $`g(n)\ne0`$，取 $`f_\pm(p)`$ 为 $`\pm\overline{g(n)}/(|g(n)|f_\pm(m))`$ 的任一个 $`a`$ 次根。两个总和之差恰等于入选点的 $`2\sum|g(n)|`$，其一的模至少是半差。若所有 $`p>P`$，改动平方距离至多 $`2\#\{\text{入选点}\}/P`$。

前缀 $`h=1`$ 选 $`(X+1)/2<p\le X+1`$，各自只在 $`p-1`$ 出现。单位 $`g`$ 由素数定理得 $`\gg X/L`$ 个，$`\mu`$ 再用下面的无平方筛取 $`k=1`$ 即可。这解释双点上限 1。

**为什么短窗连 $`O(1/L)`$ 也不行。** 取 $`H=X/L^D,I=(X,X+H],h=\ell=1`$。逐个 $`1\le k\le X/(2H)`$ 取

```math
 (X+1)/k<p\le(X+H+1)/k,\qquad n=kp-1.
```

$`p>2H`$ 且 $`p^2>2X+1`$，一个素数不能服务两点，一点也不可能有两个这种素数。素数定理用任意次对数余项，因 $`\log p=L+O_D(U)`$，总数渐近 $`H\sum_{k\le X/(2H)}1/(kL)\sim DHU/L`$。

对 $`g=\mu`$ 插入 $`\mu^2(kp-1)=\sum_{d^2\mid kp-1}\mu(d)`$。截于 $`d\le D_0=L^{D+4}`$，$`(d,k)>1`$ 无解，否则 $`p\equiv k^{-1}\bmod d^2`$。Siegel–Walfisz 给每段主项为该段 $`\int du/\log u`$ 乘 $`\sum_{d\le D_0,(d,k)=1}\mu(d)/\varphi(d^2)`$，误差 $`\ll D_0(X/k)L^{-A'}`$，取 $`A'>2D+10`$。无限和至少 $`\prod_p(1-1/\varphi(p^2))>0`$，尾绝对一致趋零。大 $`d`$ 部分对所有 $`k`$ 一起用 $`kp-1`$ 互异，至多 $`\sum_{D_0<d\le\sqrt{2X+1}}(2X/d^2+1)\ll X/D_0+\sqrt X=o(H/L)`$。所以归一化上确界 $`\gg_D U/L`$，仍容许 $`L^{-1+\varepsilon}`$。

**墙 1A，周期。** 取上节 $`r`$，$`h=r`$，双 $`\psi_r`$ 周期均值 $`1-1/r`$。双 $`\psi_r\psi_3`$ 由 CRT 得 $`-(1-1/r)/3`$。另取 $`\ell=r,b_0=1,g=\psi_r,f=1`$，归一化得 $`1+O(r/X)`$。第一函数都仍有 $`M_*\gg U`$。仅保留原距离、任意扩大移位或模数的断言失败。

**墙 1B，超线性移位。** $`h=\lfloor X^{1+\eta}\rfloor,0<\eta<1`$。总对数为 $`(1+\eta+o(1))XL`$，而 $`p\le X`$ 的贡献至多 $`X\sum_{p\le X}\log p/(p-1)+\pi(X)\log(h+X)=XL+O_\eta(X)`$。单点至多贡献 $`(1+\eta+o(1))L`$，故至少 $`\eta/(1+\eta)-o(1)`$ 比例有独占素数。取 $`g=\lambda`$ 即可。不能由此推出任何精确的次线性临界点。

**墙 2B，整除同步。** $`y=c_0\log L,h=\prod_{p\le y}p=L^{c_0+o(1)}`$，两侧均取 $`(-1)^{\#\{p\le y:p\mid n\}}`$，逐项乘积恒 1。非主及中高频仍由第五节远带、中带控制，小高度主特征对每个 $`p\le y`$ 至少付 $`1/p`$，故 $`M_*\to\infty`$。平凡扭曲也说明它只须付 $`2\sum_{p\le y}1/p`$。删去 $`p\mid h`$ 后距离为零，单纯扩大导子窗口没有修复同步。

**墙 3A，精确归约。** $`h=q,f=\chi_q`$ 时原和恰为 $`\sum g(n)\chi_q(n)`$。主弧分母可到 $`|h|L^{A_0}`$，在对数幂内引理 30 可用。更大模数的例外零点风险只是方法障碍，不能算存在零点的证明。限制根基也没有减掉主弧数、特征展开和 $`|h|Y=o(Z)`$ 的要求。

**固定幂窗口与逐个多项式模数。** 设进度参数有 $`N_0`$ 个连续取值，$`(b_0+h,\ell)=1`$，$`n+h\asymp X`$。取 $`P=N_0\sqrt L`$。$`p\nmid\ell`$ 的每个幂只占一类，其余不出现。故小素数总对数至多

```math
 N_0\sum_{p\le P}\frac{\log p}{p-1}+O(\pi(P)L)
 =N_0\log P+O(N_0+\pi(P)L).
```

无大素因子的点各花 $`L+O(1)`$。取 $`H=X^\theta,0<\theta<1,h=\ell=1`$ 时至少 $`1-\theta-o(1)`$ 比例可隔离。取 $`I=(X,2X],\ell\asymp X^\eta,0<\eta<1,b_0=0,h=1`$ 时 $`N_0\sim X/\ell`$，比例至少 $`\eta-o(1)`$。大素数超过参数长度，确实独占。第一函数取 $`\lambda`$，第二函数由 $`\lambda`$ 改造，平方距离成本 $`\le2/\sqrt L`$。这两例均允许第二函数随样本变化，不能否定固定 Chowla 对。

## 7　把七个推论各算一次

以下除第七条写明的原和外，都按 $`\ell/H`$ 归一化，使用第一节的全部移动范围。

1. **四个有序 Chowla 对。** $`\mu,\lambda`$ 在每个素数上均为 $`-1`$，故两侧从它们任取，(M) 给 $`O(L^{-1+\varepsilon})`$。$`D=100`$ 也一样。
2. **联合奇偶。** 展开 $`(1+\sigma\lambda(n))(1+\tau\lambda(n+h))/4`$，$`\sigma,\tau=\pm1`$。常数项 $`1/4+O(\ell/H)`$，交叉项用第一条。任一单点所在类为 $`b`$，令 $`d=(b,\ell)`$，写作 $`dm`$，提出 $`\lambda(d)`$。模 $`\ell/d`$ 的单位类特征展开质量为 1。逐素数幂检验 $`\lambda(m)\chi(m)=\sum_{a^2\mid m}\chi(a)^2\mu(m/a^2)\chi(m/a^2)`$。截 $`a\le L^{B+D+5}`$，原和尾项 $`\ll X/L^{B+D+5}`$。其余端点对数仍为 $`L+O_{B,D}(U)`$，Möbius 的 Siegel–Walfisz 界取任意精度后按 $`a^{-2}`$ 求和。所求为 $`1/4+O(L^{-1+\varepsilon})`$。
3. **任意单频。** $`F=\Omega`$ 或 $`\omega`$ 在互素乘法下可加，故 $`e(\alpha F)`$ 对每个实 $`\alpha`$ 都是积性单位函数。与 $`\mu`$ 或 $`\lambda`$ 配对用 (M) 得 $`O(L^{-1/2+\varepsilon})`$，含零频。
4. **逐层计数。** 把第三条乘 $`e(-\alpha j)`$ 后对 $`[0,1]`$ 积分得到 $`1_{F=j}`$。改为对 $`\alpha=a/m,\ 0\le a<m`$ 取平均得到 $`1_{F\equiv j\bmod m}`$。总变差都是 1，故任意整数 $`j`$ 和 $`m\ge1`$ 一致保留半次界。
5. **任意小素数数据。** 第一侧换成 $`\mu(n)u(s(n))`$，其中 $`|u|\le1`$。在 (T) 令 $`G_0(s)=\mu(s)u(s)`$，例外绝对值去掉 $`u`$ 即可。逐个 $`s`$ 取该组和的共轭单位相位，得分组后先取绝对值再求和仍省半次。这里不要求新权积性。
6. **粗糙测试。** 对 M 型第一侧和 $`f=R_{\exp(L^\sigma)}`$，$`0<\sigma<1`$，$`W_2`$ 恰为带素数与阈值以下素数的并集质量，至少 $`\max(\gamma,\sigma)U-O(1)`$，故指数至少 $`\max(1/2,\sigma)-\varepsilon`$。带外缺损还可相加。
7. **逐模取最坏再求和。** 对任意固定 $`P>0`$，第一条改用 $`\max(P,B)`$ 与 $`\varepsilon/2`$。每个 $`\ell\le L^P`$ 的未归一化和先对 $`b_0,1\le|h|\le L^B`$ 取绝对值最大，再求和，至多 $`HL^{-1+\varepsilon/2}\sum_{\ell\le L^P}1/\ell\ll_P HL^{-1+\varepsilon}`$。没有多项式水平的结论。

## 8　有限检查与 Lean 4.36 对接蓝图

[脚本](scripts/verify.py) 和 [日志](scripts/verify.log) 是有限复核。$`L=256`$ 的三条相邻带端点下取整为 $`3,10,116,13543`$，少于三个命中的单漏与双漏概率约为 $`0.923918,0.851067`$。$`X=12000,y=7`$ 时匹配的素数幅度和同为 $`247/210`$，两函数和分别为 359 与约 1882.981。非单位类 $`4\bmod8`$ 的四素数周期 5005 上，真实权积为 $`46/105`$，偶二阶截断为 $`1819/4004`$。这些数既不测量连续扭曲下确界，也不构成谱范数或渐近结论的验证。

伴随项目工具链为 **leanprover/lean4:v4.36.0**，命名空间为 **AllScalesEPSElliott**。这里只核对了源码声明。以下六组模块均为拟建，未编译，未做公理审计。

- 在 Stage2Elliott/SignZeroAndDefect.lean 复用 IsOneBoundedMultiplicative。类型为 $`\mathbb N\to\mathbb C`$，要求 1 处为 1，正整数上范数至多 1，正互素整数上积性。M 型另加带实阈值的素数谓词。W 用 amplitudeDefect 加有限带和。
- 在 Stage2Elliott/ElliottScale.lean 中，elliottMStar f X 是对 squaredDistance f (twistedChar χ t) (X/2) 的实数下确界，模数及高度与第五节完全相同。elliottScaleL A (1/40) f X 对应 $`T`$，不能误作 $`\log X`$。上界用 elliottMStar_le_distance，下界先证集合非空再用 le_csInf，幂次化简用 elliott_scale_absorption。
- Stage2Elliott/ClosedIntervals.lean 的 elliottClosedIntervalSum f g Y H h l b 用自然数 h、l，整数 b，求和范围为 Icc ⌈Y⌉₊ ⌊Y+H⌋₊。IntervalCorollary.lean 的半开版本为 Ioc ⌊Y⌋₊ ⌊Y+H⌋₊，相差至多一点。母尺度 $`X`$ 要与左端 $`Y`$ 分开。负位移先交换两函数，平移端点和类到 $`Y+h,b+h`$，证明正性后转自然数位移 $`|h|`$。ElliottClosedIntervalDecay 与 closed_interval_decay_of_rate 使用旧的距离范围，不能直接实例化出 (M)。

| 拟建模块 | 须证明的接口与依赖 |
|---|---|
| BandPattern / Extraction | 有序有限集首 $`K`$ 命中的唯一性，主动平方误差，正分母与互素积性抽取。 |
| ShiftKernel / RootTransport | 整数列与模环，带符号行列式，原始列双射，圆周测度拉回，核线纤维 $`p(p-1)`$。 |
| PhaseLift / Moment | 有限两点测度积，互素后期望，端点酉变换，初始列表逐个压缩和斜率格 Hölder。需迁移 [Hughes 的 Lean 4.35 项目](https://github.com/scottdhughes/chowla-shifted-primes-lean) 中相关估计并重验量词。 |
| UniformTypeI / UniformTypeII | 先固定精度和移动幂，再给 $`K,x_0`$，最后量化 $`\nu`$。列明大筛、粗糙扭曲、根等分布和大值引理，补齐 $`Y_0,R_0`$、网格和重标度导数。 |
| LocalSieve / Assembly | 独立证明有限 Bonferroni 与进度参数 CRT，统一母尺度、反向平移与两侧权，再导出 (M)、(W) 和七项应用。 |
| Adversaries | 大素数注入、根的选择、双符号差、Legendre 周期和、幅度等式。未来逐项核对签名、依赖和公理。 |

**尚未解决。** 混合单漏集能否再得有符号消号，固定内点相位的双点最佳指数是多少，如何在更大导子下保持统一估计，均未由本文解决。这些结论不涉及强哥德巴赫猜想的证明。
