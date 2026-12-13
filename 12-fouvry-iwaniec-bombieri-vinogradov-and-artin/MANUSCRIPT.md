# 把素坐标留在直线上

**OurGoldbachProofs · 工具 12 · Fouvry–Iwaniec 素数的 Bombieri–Vinogradov 定理与单底 Artin 问题**

## 0　先看一条直线，再看三个量词

在纸上画两个同心圆，取环带内的高斯整数 $`z`$。固定本原向量 $`w`$，把直线 $`z\cdot w=\ell`$ 画出来。沿线走一步 $`iw`$，素坐标 $`\ell`$ 不动。走 $`q`$ 步，连 $`z\bmod q`$ 也不动。现在有两种选择。若每个模数另选一个最坏的剩余类，就走完这 $`q`$ 步。若 $`q=rs`$ 而模 $`r`$ 的目标相同，只走 $`r`$ 步，把所有 $`s`$ 的偏差留在线内一起平方。第一种选择给定理 A，第二种给定理 B。

这幅图还解释了两项容易漏掉的费用。沿线能走多远，取决于支撑的直径除以步长。隔着许多模数看同一个 Fourier 变换，才有可能摊薄一个有理频率的贡献。因此截断端点必须先固定。等共同区间上的证明结束，再用非负性把端点交还给每个模数。

### 0.1　定理 A 的两种计数

设 $`c_1,c_2`$ 为互素正整数，$`D=c_1c_2,\ F(u,v)=c_1u^2+c_2v^2`$。令 $`\Lambda`$ 为 von Mangoldt 函数，$`\mu`$ 为 Möbius 函数，$`\tau`$ 为正除数个数。第一坐标只取正数，第二坐标取两种符号，轴上只计一次。写

```math
\begin{aligned}
 P_{F,1}(y;q,a)&=\sum_{\substack{\ell\ge1,\ m\in\mathbb Z\\
 n=F(\ell,m)\le y,\ n\equiv a\bmod q}}\Lambda(\ell)\Lambda(n),\\
 P_{F,0}(y;q,a)&=\#\{p\le y:\ p\text{ 为素数},\ p\equiv a\bmod q,\
 p=F(\ell,m),\ \ell\text{ 为素数},\ m\in\mathbb Z\},\\
 I_F(y)&=\iint_{\substack{u\ge2,\ v\in\mathbb R\\3\le F(u,v)\le y}}
 \frac{du\,dv}{\log u\,\log F(u,v)},\\
 M_{F,1}(y)&=\frac{\pi y}{2\sqrt D},\qquad M_{F,0}(y)=\tfrac12 I_F(y).
\end{aligned}
```

空积分取零。第二个计数按不同素数计，表示重数在第 3、4 节分别消去。为便于代入计算，先把所有局部常数写全。

对 $`p`$ 素数，令 $`\chi=\chi_{-4D}=(\frac{-4D}{\,\cdot\,})`$ 为 Kronecker 特征，包括其非本原情形。定义

```math
\begin{aligned}
 \rho_{F,b}(q,a)&=\#\{v\bmod q:c_1 b^2+c_2 v^2\equiv a\bmod q\},\\
 S_F^*(q,a)&=\sum_{b\bmod q}^{*}\rho_{F,b}(q,a),\\
 r_F(d)&=\#\{\nu\bmod d:c_1+c_2\nu^2\equiv0\bmod d\},\\
 \psi_p&=\frac{1-r_F(p)/p}{1-1/p},\qquad
 \Psi_F(q)=\prod_{p\nmid q}\psi_p,\qquad
 H_F(q,a)=\mathbf{1}_{(a,q)=1}\,\frac{\Psi_F(q)}{\varphi(q)^2} S_F^*(q,a).
\end{aligned} \tag{1}
```

非单位类一律以零为主项。星号只限制 $`b`$ 为单位。乘积按素数自然次序，模 1 的计数、空积均为 1。由固定非主特征的素数定理及二次以上项绝对收敛，乘积收敛且为正。逐类可有 $`H_F=0`$。对于 $`(1,D)`$，第一行为 $`\#\{v:b^2+Dv^2=a\bmod q\}`$，且

```math
\Psi_D(q)=
 \prod_{\substack{p\mid D\\p\nmid q}}\frac p{p-1}
 \prod_{p\nmid 2Dq}\left(1-\frac{\chi(p)}{p-1}\right).
 \tag{2}
```

确实，$`p\mid c_2`$ 时 $`r_F(p)=0`$，$`p\mid c_1`$ 时为 1，两系数均奇时 $`r_F(2)=1`$。其余奇素数处为 $`1+\chi(p)`$。特别 $`2\mid D`$ 在 (2) 中贡献 **2**，即使 $`\chi(2)=0`$。记 $`R_F=H_F/\Psi_F(1)`$，则

```math
R_F(q,a)=\prod_{p^e\parallel q}
 \frac{S_F^*(p^e,a)}{\varphi(p^e)^2\psi_p},\qquad
 \sum_{a\bmod q}^{*}R_F(q,a)=1. \tag{3}
```

末式在 $`p^e`$ 上来自 $`\varphi(p^e)p^e(1-r_F(p)/p)`$ 对允许的 $`(b,v)`$，再用 CRT。

对单位类，奇素数的完整答案为

```math
R_F(p^e,a)=p^{1-e}
 \begin{cases}
 \displaystyle\frac{p-\chi(p)-1-(\frac{a c_2}{p})}
 {(p-1)(p-1-\chi(p))},&p\nmid D,\\
 \displaystyle\frac{1+(\frac{a c_1}{p})}{p-1},&p\mid c_2,\\
 \displaystyle\frac{1+(\frac{a c_2}{p})}{p-1},&p\mid c_1.
 \end{cases} \tag{4}
```

好素数处，单位值的全圆锥有 $`p-\chi(p)`$ 点。可将对角型化为单位倍的二次代数范数，分裂时数 $`xy=t`$，惰性时用 $`\mathbb F_{p^2}^\times`$ 的范数核。减去 $`b=0`$ 的 $`1+(\frac{ac_2}{p})`$ 点。坏素数处分别有 $`p(1+(\frac{ac_1}{p}))`$ 和 $`(p-1)(1+(\frac{ac_2}{p}))`$ 个星号点。每个单位值解至少一个偏导为单位，每升一层恰有 $`p`$ 个提升。代入 (3) 即得 (4)。因此好素数处分子中的符号对主型是 $`(\frac{aD}{p})`$，奇 $`p\mid D`$ 时主型的比例是 $`(1+(\frac a p))/(p-1)`$。

**定理 A（全模数）。** 设 $`i=0,1`$，记

```math
\mathcal E_{F,i}(x;q,a)=
 \sup_{0\le y\le x}\lvert P_{F,i}(y;q,a)-H_F(q,a)M_{F,i}(y)\rvert.
```

对每个固定 $`F`$，不论 $`h(-4D)\ge1`$ 取何值，对任意固定 $`0\le\theta_F<1/8,\ J>0,\ C\ge0`$，有

```math
\sum_{q\le x^{\theta_F}}\tau(q)^C\max_{a\bmod q}\mathcal E_{F,i}(x;q,a)
 \ll_{F,\theta_F,C,J} x(\log x)^{-J}. \tag{A}
```

指数范围对所有型相同。对主型 $`(1,D)`$ 且 $`D`$ 平方自由，任给固定 $`E_0>0`$，在 $`D\le(\log x)^{E_0}`$ 上右边还可统一取 $`O_{\theta_F,C,J,E_0}(xD^{-1/2}(\log x)^{-J})`$。以下用 Dirichlet GRH（grh-lean）和 Dedekind ERH（2026 年 12 月）两条外部零点定理，所用的准确命题和其他输入列在第 7 节。非零角型另作解析证明。

### 0.2　定理 B 和推论 C 的共同剩余类

此后 $`F(u,v)=u^2+v^2`$ 时省去下标 $`F`$，称所得不同素数为 FI 素数。记 $`\mathcal P_{\mathrm{FI}}(x)`$ 为其中不超过 $`x`$ 的集合，$`\pi_F(x)`$ 为其势。

**定理 B（可分解模数）。** 给定

```math
1/8\le\theta=\theta_{\mathrm{FI}}<3/22,\qquad
 4\theta-1/2<\sigma<1/4-3\theta/2,
\quad
 \mathcal Q_{\theta,\sigma}(x)=
 \{rs:r,s\in\mathbb Z_{>0},\ r\le x^{\theta-\sigma},\ s\le x^\sigma\}.
```

同一模数只计一次，允许不互素的分解。对 $`i=0,1,\ J>0,\ C\ge0`$，有

```math
\sup_{a\in\mathbb Z}
 \sum_{q\in\mathcal Q_{\theta,\sigma}(x)}\tau(q)^C\mathcal E_i(x;q,a)
 \ll_{\theta,\sigma,C,J} x(\log x)^{-J}. \tag{B_{\mathrm{FI}}}
```

在整个区间可取 $`\sigma=1/22`$。整数 $`a`$ 可以随 $`x`$ 变化。先选一个 $`a`$，然后逐模分别选 $`y`$。若良可分权在上述分割下为两条固定除数阶有界序列的卷积，支撑自动包含在此集合中，系数绝对值由固定次除数幂控制。故连乘权后的绝对误差和也满足此式。三重良可分权合并两段后同理。

**推论 C（因子落在区间内）。** 若

```math
4\theta-1/2<b_1<b_2<1/4-3\theta/2,
```

则定理 B 的模数集可换成所有 $`q\le x^\theta`$ 中有一个因子落入 $`[x^{b_1},x^{b_2}]`$ 的模数。它们在最高倍增块内占正比例。例如 $`(\theta,b_1,b_2)=(0.13,0.03,0.05)`$。证明在第 5 节末尾。所有分布指数均取开上端，取极限只在固定内部参数的估计之后进行。

### 0.3　FI 常数的三次自检

设 $`e(t)=e^{2\pi i t}`$，$`Nz=z_1^2+z_2^2,\ z\cdot w=\Re(z\bar w)`$，$`\ell`$ 为正整数，$`m`$ 遍历有符号整数。局部尺度用 $`X,L=\log X`$，全局用 $`x`$。所有环带常数固定，$`\ll_{\log}`$ 表示允许 $`L`$ 的固定次幂。先考虑 $`q\ge1,(a,q)=1`$。模 1 的剩余类、单位群、空乘积均按单元素或值 1 理解。写

```math
S_q(a)=\sum_{b\bmod q}^{*}\rho_b(q,a),\quad
 \rho_b(q,a)=\#\{v\bmod q:v^2+b^2=a\bmod q\},\quad
 \Psi(q)=\prod_{p\nmid q}(1-\chi_4(p)/(p-1)).
```

由固定模 4 的素数定理及分部求和，$`\sum_p\chi_4(p)/p`$ 按自然次序收敛，其余对数项绝对收敛，所有单因子正。于是

```math
H(q,a)=\frac{\Psi(q)S_q(a)}{\varphi(q)^2}
 =\frac{\Psi(1)}{\varphi(q)}
 \underbrace{\frac{S_q(a)}{\varphi(q)}
 \prod_{p\mid q}(1-\chi_4(p)/(p-1))^{-1}}_{\Xi(q,a)} .
```

这与 [Grimmelt，式 (17)–(19) 和推论 1.4](https://arxiv.org/pdf/1809.10008#page=6) 一致，该推论的模数范围是对数幂。由 CRT，$`\Xi`$ 对模数可乘。对奇素数 $`p`$，§1 给
$`S_{p^e}=p^{e-1}(p-\chi_4(p)-1-(a/p))`$，减项正是 $`b=0\bmod p`$ 的点。故

```math
\frac{H(p^e,a)}{\Psi(1)}=
 \frac{p-\chi_4(p)-1-(a/p)}{p^{e-1}(p-1)(p-1-\chi_4(p))}.
```

特别 $`e=1`$ 时为 $`1/p+O(p^{-2})`$。模 2 时 $`b`$ 奇 $`v`$ 偶，$`S_2=1`$。模 4 时 $`S_4(1)=4,S_4(3)=0`$。对 $`e\ge3`$，奇数平方恰为 $`1\bmod8`$ 的单位，每个有四根（从模 8 开始，把根按差 $`2^{e-1}`$ 配对，升一层时一半消失、另一半各升成两根）。在 $`a=1\bmod4`$ 时，偶 $`v`$ 中恰有一半满足 $`a-v^2=1\bmod8`$，故 $`S_{2^e}=2^e`$。于是 $`\Xi(2,1)=1,\ \Xi(2^e,a)=2\mathbf{1}_{a=1(4)}`$ 对 $`e\ge2`$ 成立。只含一重 2 时不能加模 4 的过滤。模 1 有 $`H(1,0)=\Psi(1)`$。这里的 $`\pi/2`$ 在第 2 节 由半平面面积直接算出。由 (1.1) 及 Euler 乘积有 $`\max_a H(q,a)\ll_{\log}1/q`$。

**为何要乘单位指示函数。** 例如 $`q=5,a=0`$ 有 $`S_5(0)=8`$，左边只可能有 $`n=5^j`$。若欲对全体 $`a`$ 最大化，定义非单位主项为零。任选 $`p\mid(a,q)`$，则 $`\Lambda(n)\ne0`$ 强制 $`n=p^j`$，每模花费 $`O(L^4)`$ 即够（$`r_2(p^j)\le4(j+1)`$）。无权素数至多一个。轴 $`m=0`$ 只给 $`\ell^2`$，带权 $`O(\sqrt x\log^2 x)`$ 每模，无权为零。$`\ell=2`$ 每模同阶上界。若只取 $`m>0`$，带权常数减半。若 $`4\mid q,a=3\bmod4`$，平方和本身无解。

再检查一次积分的第二项。把 $`I=I_{(1,1)}`$ 写成极坐标，面积元是 $`y\,ds\,d\phi/2`$。

延拓到 $`u=2`$ 的缺带因被积函数有界而可控。积分首项为 $`\pi y/\log^2 y`$。更精确地置 $`s=(u^2+v^2)/y,\ u=\sqrt{ys}\cos\phi`$，在 $`s\ge y^{-1/4},\cos\phi\ge y^{-1/8}`$ 展开两分母，余区有幂小面积。令 $`L_y=\log y`$，则

```math
I(y)=\frac{\pi y}{L_y^2}\left(1+\frac{2+2\log2}{L_y}+O(L_y^{-2})\right).
```

确实一阶项是 $`-2\log s-2\log\cos\phi`$，两者二次矩可积，$`\int_0^1\log s\,ds=-1`$，半圆上 $`\log\cos\phi`$ 的均值为 $`-\log2`$（倍角公式）。故即使 $`q=1`$ 也不能以首项替换后要求任意 $`J`$。

### 0.4　五条推论的准确范围

写 $`L=\log x,\ \lambda=\log L,\ \kappa_0=\pi\Psi(1)/2,\ g(d;c)=H(d,c)/\Psi(1)`$，故 $`\pi_F(x)\sim\kappa_0 x/L^2`$。以下移位 $`a\ne0`$ 固定，只计 $`p+a>0`$。用 $`\omega,\Omega`$ 分别数不同和计重的素因子，$`P_j`$ 指满足 $`\Omega(n)\le j`$ 的正整数。约定 $`P^-(1)=\infty,\ P^+(1)=1`$。

**推论 1（原根）。** 对固定非零整数 $`b`$，若 $`\lvert b\rvert`$ 非平方，则每个充分大的 $`(x/2,x]`$ 都有 $`\gg_b x/L^2`$ 个 FI 素数以 $`b`$ 为原根。若绝对值为平方则没有。对任意固定 $`\lvert b\rvert>1`$ 和任意趋于无穷的 $`\psi`$，相对密度一的 FI 素数满足 $`\operatorname{ord}_p b>(p-1)/\psi(p)`$。推论 2 的第三个粗糙子族中，2 是原根的比例趋于一。

**推论 2（移位与逐个偶数）。** 依次取 $`n=p+a`$（非零偶移位）、$`n=N-p`$（$`x=N`$ 为充分大偶数）、$`n=(p-1)/4`$（$`p\equiv5\bmod8`$）。三列均有至少 $`5.27\,\mathfrak S(h)X_{\mathcal A}/L`$ 个不同的 $`p\in\mathcal P_{\mathrm{FI}}(x)`$ 使 $`n`$ 是平方自由的 $`P_6`$ 且 $`P^-(n)\ge x^{1/56}`$。这里 $`X_{\mathcal A}=\Psi(1)I(x)/2`$，第三列再减半。奇素数上 $`h(r)=g(r;c)`$，依次取 $`c=-a,N,1`$，$`h(2)=0`$，$`\mathfrak S(h)=\prod_r(1-h(r))/(1-1/r)`$。

**推论 3（最大素因子）。** 每个固定 $`0<c<1/2-(3/8)e^{-7/8}`$，都有正比例的 FI 素数满足 $`P^+(p+a)>p^c`$，尤其可取 $`0.34367`$。

**推论 4（Titchmarsh）。** 令

```math
C_{\mathrm{HL}}(a)=\kappa_0 D_2(a)\prod_{r>2,\ r\ {\mathrm{prime}}}
 (1-1/r+g(r;-a)),\qquad
 D_2(a)=\begin{cases}1/2&2\mid a,\\1&a\equiv1\bmod4,\\2&a\equiv3\bmod4.\end{cases}
```

则 $`T_a(x)=\sum_{p\in\mathcal P_{\mathrm{FI}}(x),\ p+a>0}\tau(p+a)\asymp_a x/L`$。比值 $`T_a(x)L/(C_{\mathrm{HL}}(a)x)`$ 的下、上极限在 $`[0.25,8.60611]`$ 内，用定理 B 后在 $`[0.25934,8.591]`$ 内。前一上界的原式是 $`2(1/8+\log24+1)=8.60610766\ldots`$，四位小数的 8.6061 只作近似。

**推论 5（Erdős–Kac 与 Kubilius）。** 在 $`\lvert a\rvert+1<p\le x`$ 的 FI 素数上均匀抽样。对 $`f=\omega,\Omega`$，$`(f(p+a)-\lambda)/\sqrt\lambda`$ 与标准正态的分布函数一致距离为 $`O_a((1+\log\lambda)/\sqrt\lambda)`$。截断中心矩在 $`k=o(\lambda^{1/3})`$ 内满足第 6.5 节的高斯估计。并且

```math
\mathbb E(\Omega-\omega)(p+a)=
 2\mathbf{1}_{a\equiv-1\bmod4}+
 \sum_{r>2,\ r\ {\mathrm{prime}}}\frac{g(r;-a)}{r-1}+o(1).
```

对所有 $`r\le y`$ 的完整赋值向量，以独立变量 $`\Pr(Z_r\ge j)=g(r^j;-a)`$ 逼近。全变差距离为 $`O_{a,A,\theta}(\exp(-c_\theta\log x/\log y)+L^{-A})`$，其中 $`0<\theta<1/8,\ A>0,\ 2\le y\le x`$。距离趋零当且仅当 $`\log y=o(\log x)`$。

下文公式按用途保留编号。第 1 至 3 节中的 (4.4)、(5.3)、(7.1) 分别指直线 Parseval、投影矩和方向覆盖。第 4 节的整型公式、第 6 节的筛法与概率公式各自局部编号，跨节引用附上小节名。

## 1　局部圆锥、投影矩与小分母 Fourier 引理

### 1.1　先数点，再数点对

**(1.1)。** 奇素数上以 $`\chi=(\cdot/p)`$ 记二次特征。因 $`(x-y)(x+y)=s\ne0`$ 有 $`p-1`$ 解，$`\sum_x\chi(x^2-s)=-1`$。所以 $`x^2+y^2=s`$ 有 $`p-\chi(-1)`$ 解。每解的一个偏导为单位，升一层时两个增量满足一个非零线性方程，恰有 $`p`$ 个选择。若 $`p^f\parallel h,\ p^e\parallel q,\ 1\le f\le e`$，指定解有 $`p^{e-f}`$ 个提升。$`f=0`$ 时用全数。对 2，先定奇坐标的位置，再选择符合给定剩余类的偶坐标，至多 $`2^{e-f}`$ 种，奇平方根至多四种，包括 $`e=1,2`$。CRT 得

```math
\#\{\gamma\bmod q:N\gamma=s,\ \gamma=\delta\bmod h\}
 \le 8(q/h)\prod_{p\mid q}(1+1/p).
```

这对 $`h=1,q`$ 也成立。用 $`\prod_{p\mid q}(1+1/p)\le\sum_{d\mid q}1/d`$ 即可。边长 $`U,V\ge q`$ 的盒内每个类至多 $`(U/q+1)(V/q+1)`$，故解数 $`\ll_{\log} UV/q`$。

**(1.2)。** 此处和下文均要求 $`a`$ 为单位。局部 $`j=\min(v_p(a-b^2),e)`$。$`j=e`$ 时根数 $`p^{\lfloor e/2\rfloor}`$，$`j<e`$ 奇时为零，$`j=2r<e`$ 时写 $`v=p^r v'`$，单位平方根至多四个再乘 $`p^r`$。$`j>0`$ 的 $`b`$ 至多 $`4p^{e-j}`$ 个，$`j=0`$ 至多 $`p^e`$ 个。因此局部二次矩 $`\le64(e+1)p^e`$，CRT 及固定次除数界给 $`O_\epsilon(q^{1+\epsilon})`$。这一步没有把诱导特征当本原特征。

下面把会在长方向出现的投影困难提前解决。若法向量模某素数恰沿圆锥的零方向，坐标旋转可能不可逆。记 $`n_h(b)`$ 为单位范数 $`s\bmod h`$ 上投影值为 $`b`$ 的解数。

写线性形式为 $`p=(p_1,p_2)`$，$`D_p=p_1^2+p_2^2`$，$`(p_1,p_2,h)=1`$。在 $`l^j\parallel h`$ 上，若 $`D_p`$ 是单位，则 $`v\mapsto(p\cdot v,p_1v_2-p_2v_1)`$ 可逆，第二坐标平方为 $`D_p s-b^2`$，由 (1.2) 得二次矩。若 $`l`$ 奇且 $`l\mid D_p`$，两坐标均为单位，代入 $`v_1=(b-p_2v_2)/p_1`$ 得

```math
D_p v_2^2-2bp_2 v_2+b^2-p_1^2s=0 .
```

$`l\mid b`$ 时模 $`l`$ 矛盾，否则模 $`l`$ 唯一解且导数为单位，每层唯一提升。若 $`l=2\mid D_p`$，$`p_1,p_2`$ 均奇，$`D_p=2\bmod8`$，$`Nv=s`$ 迫一奇一偶，$`b`$ 奇。第二坐标有至多四个根。给定两坐标像后，消去第一变量只余 $`D_p v_2=\mathrm{const}\bmod2^j`$，至多两个解。故每 $`b`$ 至多八个。相乘得
$`\sum_{b\bmod h} n_h(b)^2\le h\prod_{l^j\parallel h}64(j+1)\ll_\epsilon h^{1+\epsilon}`$，包括 $`h=1`$。

### 1.2　把坏素数也放进投影矩

下文的整二次型记为 $`Q(x)=x^t M x`$，$`M`$ 对称整矩阵，$`\det M=D`$，二次多项式本原。包含 $`F`$ 及 第 4 节中全部理想型。对 $`(s,q)=1`$，记 $`N_Q(q,s)=\#\{x\bmod q:Q(x)=s\}`$。有

```math
N_Q(q,s)\le 8\,2^{\omega_0((D,q))}q\prod_{p\mid q}(1+1/p),\quad
 \#\{\text{指定模 }h\text{ 解在模 }q\text{ 的提升}\}
 \le 8\,2^{\omega_0((D,q))}\frac qh\prod_{p\mid q}(1+1/p)
 \quad(h\mid q), \tag{1.1}
```

$`\omega_0(n)`$ 表示不同素因子数。奇素数先选一个 $`Q`$ 取单位的基向量，配方化为 $`u x^2+v y^2,\ u`$ 为单位，$`uv`$ 与 $`D`$ 相差单位平方。好素数首层如 第 0 节，坏素数首层 $`p(1+(\frac{su}{p}))`$，以后每层乘 $`p`$。在 2 处，至少一个对角元奇，亦可整二进配方。对于 $`2^e`$ 层单位值，选一个系数和坐标都奇的项，另一坐标任取后至多四根。指定模 $`2^j`$ 的点后自由坐标只有 $`2^{e-j}`$ 种。精确全数可取对角化后的下式

```math
N_Q(2^e,s)=\sum_{y\bmod2^e}\mathcal R_{2,e}((s-vy^2)/u),
```

奇层同样可用此式。对主型直接取 $`u=1,v=D`$。边长 $`Y\ge q`$ 的盒有 $`\ll_L Y^2/q`$ 个解。增长 $`D`$ 时可将 (1.1) 中额外因子统一界为 $`8\tau(q)^2`$。

**退化投影的统一形式。**

令 $`h\ge1,\ (s,h)\mid D,\ (\xi_1,\xi_2,h)=1`$，

```math
n_h(b)=\#\{x\bmod h:Q(x)=s,\ \xi^t x=b\bmod h\}.
```

下面的定量版本同时解决非单位的移向范数。

```math
\boxed{\displaystyle
 \sum_{b\bmod h} n_h(b)^2
 \le h\,(D,h)^6\prod_{p^e\parallel h}64(e+1)
 \ll_\epsilon (D,h)^6 h^{1+\epsilon}.} \tag{5.3}
```

按 CRT 只须证 $`h=p^e`$。取可逆坐标以 $`b=\xi^t x`$ 为第一分量，第二基向量可取 $`(-\xi_2,\xi_1)`$，第一基向量选使行列式为 1。可在 $`\mathbb Z_p`$ 中操作。写

```math
Q=a_0 b^2+2c b y+d y^2,\quad a_0d-c^2=D,\qquad
 d=\xi^t\operatorname{adj}(M)\xi.
```

置 $`k=v_p(D)`$。若 $`e\le k`$，平凡界 $`p^{3e}`$ 足够。否则 $`v_p(s)\le k`$。

* 若 $`v_p(d)\le 2k`$，必要条件是

```math
(dy+cb)^2=ds-D b^2\bmod p^e .
```

映射到左侧的平方根时核至多 $`p^{2k}`$。分组 $`j=\min(e,v_p(ds-D b^2))`$，每个 $`b`$ 有至多 $`4p^{2k+j/2}`$ 解。$`j\le k`$ 时用全部 $`p^e`$ 个 $`b`$。$`j>k`$ 时须 $`p^k\mid ds`$，除以 $`p^k`$ 后得到模 $`p^{j-k}`$ 的 $`b^2`$ 同余，右侧赋值至多 $`2k`$。由上述平方根计数，这样的 $`b`$ 至多 $`4p^{e-j+2k}`$ 个。每层贡献至多 $`64p^{e+6k}`$。
* 若 $`v_p(d)>2k`$，必有 $`2v_p(c)=k`$。任何解满足 $`v_p(b)\le k`$，否则三项全被 $`p^{k+1}`$ 整除。对同一 $`b`$ 的两解相减，

```math
(y-y')(2cb+d(y+y'))=0\bmod p^e .
```

奇 $`p`$ 时第二因子赋值 $`v_p(cb)\le 3k/2`$。$`p=2`$ 时把解分为两种奇偶，在同组内第二项赋值至少 $`2k+2`$，第一项赋值至多 $`1+3k/2`$。故每个 $`b`$ 至多 $`4p^{3k/2}`$ 个根。这包括好素数处 $`p\mid Q^*(\xi)`$ 的全部高层，奇好素数此时至多一根。

这证明了乘积界，最后一步用固定次除数界。取 $`\xi=(1,0)`$ 已给固定型的 (1.2)。对主型还需要较强的

```math
\sum_{b\bmod q}\rho_{D,b}(q,a)^2
 \ll_\epsilon (q,D)q^{1+\epsilon},\qquad (a,q)=1. \tag{1.2}
```

事实上对 $`p^e\parallel q`$，令 $`k=\min(e,v_p(D)),\ j=\min(e,v_p(a-b^2))`$。只有 $`j\ge k`$ 才有根，根数至多 $`4p^{(k+j)/2}`$，可能的 $`b`$ 至多 $`4p^{e-j}`$ 个，包括 $`j=e`$。每层至多 $`64p^{e+k}`$。这也解释了为何不能对增长的 $`D`$ 忽略坏素数。

### 1.3　为什么只须在小圆盘内看见 Möbius 的符号

**小分母 Fourier 引理。** 本段的 $`D`$ 是任意固定的对数指数，与型的判别式无关。 令 $`A`$ 在 $`X`$ 的两个固定正幂之间，$`\alpha(z)=\mu(Nz)\mathbf{1}_{Nz\in I}`$，$`I\subset[cA^2,CA^2]`$ 任意子区间。统一地对 $`u\le L^D,\ \lvert v\rvert\le L^D,\ p\in\mathbb Z^2`$，有

```math
F(t):=\sum_z\alpha(z)e(z\cdot t),\qquad
 \lvert F(p/u+v/A)\rvert\ll_{D,j} A^2L^{-j}. \tag{1.3}
```

**(1.3) 的算术部分。** 固定 $`0<c_1<c_2,\ X^{c_1}\le A\le X^{c_2}`$，$`I\subset[cA^2,CA^2]`$，$`\alpha(z)=\mu(Nz)\mathbf{1}_I(Nz)`$，零点取零。对 $`u\le L^D,\ p\in\mathbb Z^2,\ \lvert v\rvert\le L^D`$，先在整环 $`\mathcal O=\mathbb Z[i]`$ 中按 $`z=c\bmod(u)`$ 拆开，$`e(p\cdot z/u)`$ 成为常数。取 $`(\delta)=(c)+(u),\ \mathfrak q=(u)/(\delta)`$。逐素理想取最小赋值说明

```math
z=\delta z',\qquad z'\equiv c/\delta\bmod\mathfrak q,\qquad
 (c/\delta,\mathfrak q)=1.
```

反推只须乘 $`\delta`$。零类时 $`\mathfrak q=(1)`$，其条件为空。$`N\delta\mid u^2`$，非平方自由整类为零。其余由有理整数 Möbius 函数的定义精确得到

```math
\mu(Nz)=\mu(N\delta)\mu(Nz')\mathbf{1}_{(Nz',N\delta)=1}.
```

最后的互素性在有理素数层面。它会同时删掉分裂素数的两支。

在 $`(\mathcal O/\mathfrak q)^\times`$ 以
$`\varphi_{\mathcal O}(\mathfrak q)^{-1}\sum_\xi\overline{\xi(c/\delta)}\xi(z')`$
展开，特征在非单位上取零。对角频 $`m\in\mathbb Z`$，生成元 $`z'`$ 的四个相伴元之和给
$`\sum_{k=0}^3(\xi(i)i^m)^k=4\mathbf{1}_{\xi(i)i^m=1}`$。
即使模理想把某些单位识别了，原来的四个非零格点仍不同。相容时 $`\lambda((z'))=\xi(z')(z'/\lvert z'\rvert)^m`$ 定义在与 $`\mathfrak q`$ 互素的理想上，高斯环为 PID，故没有未计的理想类。有限导子整除 $`\mathfrak q`$，范数至多 $`u^2`$。将 $`\lambda`$ 在坏素理想取零，以 $`L_{\mathfrak q}`$ 记对应缺因子 $`L`$ 函数。

令 $`D_\delta=N\delta,\ x_p=p^{-s}`$。按有理素数成组展开

```math
\mathcal F(s)=\sum_{\mathfrak a\ne0}
 \frac{\mu(N\mathfrak a)\mathbf{1}_{(N\mathfrak a,D_\delta)=1}
 \lambda(\mathfrak a)}{(N\mathfrak a)^s}
 =L_{\mathfrak q}(s,\lambda)^{-1}E(s).
```

理想相乘若有共同有理素因子不适用一般乘法性，以上分组用的是不同有理素数之间的独立性。下表中 $`a_1,a_2`$ 是两支的取值，$`a_1`$ 也用于单支。$`E_p`$ 为中列除右列。

| 局部情形 | $`\mathcal F_p`$ | $`(L_{\mathfrak q}^{-1})_p`$ |
|---|---|---|
| $`p\nmid D_\delta,\ p=1(4)`$ | $`1-(a_1+a_2)x_p`$ | $`(1-a_1x_p)(1-a_2x_p)`$ |
| $`p\nmid D_\delta,\ p=3(4)`$ | $`1`$ | $`1-a_1x_p^2`$ |
| $`2\nmid D_\delta,\ p=2`$ | $`1-a_1x_2`$ | $`1-a_1x_2`$ |
| $`p\mid D_\delta`$ | $`1`$ | 同分解型右列，仍令坏支取零 |

一支坏而共轭支好的情形，若 $`p\nmid D_\delta`$ 两列同为 $`1-a_2x_p`$，若 $`p\mid D_\delta`$ 则 $`E_p=(1-a_2x_p)^{-1}`$。在这里的整数 $`u`$ 下，单侧删支通常已经伴随 $`p\mid D_\delta`$。惰性素理想的范数为 $`p^2`$，分歧素理想平方的范数为 4，均解释了截断。任意固定 $`\sigma_0>1/2`$ 上好因子 $`E_p=1+O_{\sigma_0}(p^{-2\sigma})`$。改用本原 $`L`$ 再付 $`\prod_{p\mid uD_\delta}(1-p^{-\sigma_0})^{-O(1)}\ll L^{O_D(1)}`$，所以无需在修正积上取对数或假设它无零。

**(1.3) 的解析部分。** 用两端宽 $`A^2 L^{-H}`$ 的平滑阶跃夹逼或卷积。极短区间容许两带重叠。单位方块覆盖圆环给总误差 $`O(A^2L^{-H}+A)`$，在拆类前计一次。写 $`Y=A^2/D_\delta,\ r=Nz'/Y,\ \phi=\arg z'`$。剩余权为

```math
g(r,\phi)=g_0(r)e\big(v\cdot(\sqrt r\,e^{i(\phi+\arg\delta)})\big),
\quad
 G_m(s)=\int_0^\infty\int_0^{2\pi}
 g(r,\phi)e^{-im\phi}r^s\frac{d\phi}{2\pi}\frac{dr}{r}.
```

这里将复数认作二维向量。$`r`$ 在固定紧子区间，$`\log r=2\log(\lvert z'\rvert\lvert\delta\rvert/A)`$。链式法则给总阶 $`k`$ 的导数 $`O_k(L^{kM})`$，可取 $`M=H+D+3`$。在 $`3/4\le\sigma\le2`$ 沿较大频率分部积分得

```math
\lvert G_m(\sigma+it)\rvert\le C_k\min(1,L^{kM}(1+\lvert m\rvert+\lvert t\rvert)^{-k}).
```

Fourier–Mellin 反演在 $`\sigma=1+1/L`$ 给相容项
$`4(2\pi i)^{-1}\int G_m(s)Y^s\mathcal F(s)\,ds`$。
绝对级数 $`\le\zeta_{\mathbb Q(i)}(1+1/L)\ll L`$。取 $`T=L^{H'}`$，固定 $`H'>M+2`$，则截去 $`\max(\lvert m\rvert,\lvert t\rvert)>T`$ 的费用除 $`Y`$ 后为 $`O_k(L^{1+kM}T^{2-k})`$ 每类（特征取平均）。可用任意大的固定 $`k`$ 吸收 $`u^2`$ 和精度。

所用经典输入为 Hecke $`L`$ 函数的解析延拓、函数方程、完备函数的一阶 Hadamard 乘积、Stirling 界和固定域上的凸性界，以及有限阿贝尔类域的 zeta 分解。为消除对角指标编号的疑义，直接给所需无零区推论，亦可对照 [Khale 等，定理 2.5](https://arxiv.org/pdf/2008.09677#page=10)。$`m=0`$ 时本原化后为射线类特征。射线类域的 Dedekind zeta 分解中非平凡因子整，在 $`1/2<\sigma<1`$ 任一零都会给 zeta 零。在 1 处两 zeta 的极点皆单，有限非主因子均非零。主因子按极点处理。删因子在 $`\sigma>0`$ 无零。这里只用 Dedekind ERH 确定零的位置，不用随类域次数增长的误差常数。

$`m\ne0`$ 时，$`\lambda,\lambda^2`$ 的无穷分量在单位圆上的频率分别为 $`m,2m`$，均非纯范数虚幂，故无极点。取 $`\mathcal C=10^3(1+N\mathfrak q)(3+\lvert m\rvert+\lvert t\rvert)^2`$。对 $`1<\sigma\le2`$，将 $`-\Re L'/L`$ 用于 $`\zeta_{\mathbb Q(i)}(\sigma), L(\sigma+it,\lambda), L(\sigma+2it,\lambda^2)`$，分别乘 $`3,4,1`$。同删坏素后 Euler 和非负，因为每个素理想幂上是 $`2(1+\cos v)^2`$。本原化或补坏素的误差 $`\ll\sum_{\mathfrak p\mid\mathfrak q}\log N\mathfrak p/(N\mathfrak p-1)\ll\log\mathcal C`$。对本原完备函数取实部对数导数，函数方程在中心线给 Hadamard 常数实部与 $`\sum_\rho\Re(1/\rho)`$ 抵消（非自对偶时用 $`\rho\leftrightarrow1-\bar\rho`$）。于是负对数导数实部等于极点项、$`O(\log\mathcal C)`$ 和
$`-\sum_\rho(\sigma-\Re\rho)/\lvert\sigma+it-\rho\rvert^2`$
之和，后者各项非正。保留一个 $`\beta+it`$ 得

```math
0\le3/(\sigma-1)-4/(\sigma-\beta)+C\log\mathcal C.
```

令 $`\sigma-1=c/\log\mathcal C,\ Cc<1/4`$，若 $`1-\beta<c/(10\log\mathcal C)`$ 即矛盾。因而在 $`\lvert t\rvert\le T+2,\lvert m\rvert\le T`$ 内可用宽 $`4b/\log L`$ 的无零区，$`b>0`$ 只依先定参数。

主特征把本原 $`L`$ 改为 $`L_*=(s-1)L/(s+2)`$，其余取 $`L_*=L`$。在 $`1+b/\log L+it`$ 为心、半径 $`3b/\log L`$ 的圆内取解析对数，中心由 Euler 级数及极点因子有 $`\lvert\log L_*\rvert\ll\log L`$，圆上由凸性有 $`\Re\log L_*\ll\log L`$。Borel–Carathéodory 到半径 $`2b/\log L`$ 给 $`\lvert\log L_*\rvert\ll\log L`$。还原 $`1/L=(s-1)/((s+2)L_*)`$ 时 1 是零点。于是整个移线区域 $`\lvert\mathcal F\rvert\ll L^{C_0}`$，其中 $`C_0`$ 已固定。两个水平边的总费用除 $`Y`$ 后 $`\ll_k L^{C_0+kM}T^{1-k}`$，此时增大 $`k`$ 不改变 $`H'`$ 或 $`C_0`$。新竖边相对 $`Y`$ 至多
$`L^{C_0}T^2\exp(-b\log Y/\log L)`$。
因 $`\log Y\gg\log X`$，总和满足 (1.3)。这也证明不存在隐藏的幂大角频或高斯导子。至多 $`\sum_{u\le L^D}u^2\ll L^{3D}`$ 个圆盘、每个面积 $`\ll L^{2D}/A^2`$，以更大的 $`j`$ 使用点值即得所需积分。下文只对同一 $`\alpha`$ 用此结论。

## 2　从 Vaughan 恒等式到 Type I 的主项

### 2.1　先在原数列上截断

固定 $`X<n\le 2X`$ 内任一公共子区间，$`q\le X^\theta`$，每个模数独立选一个单位类 $`a_q`$。CS 表示 Cauchy–Schwarz 不等式。先留大素坐标 $`\ell>\sqrt X L^{-H}`$，写 $`\lambda_\ell=\log\ell`$，其他地方置零。

对固定 $`k`$，$`\tau(n)^k\le\tau_{2^k}(n)`$。局部可把 $`k`$ 个 $`0`$ 到 $`e`$ 间整数编码为 $`e`$ 个嵌套子集（第 $`r`$ 个集合记录哪些整数至少 $`r`$），记录每种子集的次数即可复原。对前 $`2^k-1`$ 个因子用调和和得 $`\sum_{n\le 2X}\tau(n)^k\ll_k XL^{2^k-1}`$。$`r_2(n)\le4\tau(n)`$ 由分解型立即得。

在模数块 $`R<q\le2R`$（首块单独含 1），$`J(n)=\sum_q\mathbf{1}_{n=a_q(q)}`$。CRT 给

```math
\sum_{n\le2X}J(n)^2\le 2X\sum_{q,q'}1/[q,q']+O(R^2)
 \ll X\log(2R)+R^2.
```

末步按 $`g\mid q,q'`$ 展开 $`(q,q')=\sum_{g\mid q,q'}\varphi(g)`$。若 $`R^2\le X`$，则

```math
\sum_{n\in I}J(n)\tau(n)^k
 \le \Big(\sum_{n\in I}J(n)\Big)^{1/2}
 \Big(\sum_{n\le2X}J(n)^2\Big)^{1/4}
 \Big(\sum_{n\le2X}\tau(n)^{4k}\Big)^{1/4}
 \ll_{\log}\sqrt{X(\lvert I\rvert+R)}.
```

第一因子来自各模至多 $`1+\lvert I\rvert/q`$。若只计某些表示，设重数 $`r'(n)\le r_2(n)`$，则先对带模表示用 CS，第一因子换为 $`(\sum J r')^{1/2}`$，第二平方和 $`\sum J r'\tau^{2k}\ll_{\log}X`$。在 $`\ell\le\sqrt X L^{-H}`$ 时长方形两边均大于 $`q`$，用 (1.1) 得第一因子的平方 $`\ll_{\log} XL^{-H}`$。$`\ell`$ 为次数至少 2 的素数幂者至多 $`O(X^{1/4}L)`$ 个，每模与 $`m`$ 配对至多 $`O(X^{3/4}L)`$。外层高次幂每模 $`O(X^{1/2+\epsilon})`$（含权及表示）。在所用范围 $`\theta<1/4`$ 都有幂余量。保留的 $`\ell`$ 大于每个 $`q`$。模数依赖的上限不在此处私自放入 $`I`$。

写 $`y=X^\alpha,\ z_0=X^\beta`$，$`\alpha,\beta>0,\ \alpha+\beta<1`$，这里指数 $`\alpha`$ 与系数 $`\alpha(z)`$ 依自变量区分。由 $`\mu*1=\mathbf{1}_{\{1\}}`$ 及 $`\Lambda*1=\log`$，在 $`n>z_0`$ 有

```math
\Lambda(n)=\sum_{\substack{b\mid n\\b\le y}}\mu(b)\log(n/b)
 -\sum_{\substack{bc\mid n\\ b\le y,\ c\le z_0}}\mu(b)\Lambda(c)
 +\sum_{\substack{bd=n\\b>y}}\mu(b)\underbrace{\sum_{c\mid d,\ c>z_0}\Lambda(c)}_{\beta_0(d)\le\log d}.
 \tag{2.1}
```

令 $`y=X^\alpha,z_0=X^\beta`$。分开
$`\Lambda=\mu_{\le y}*\log+\mu_{>y}*1*\Lambda`$，再将最后的 $`\Lambda`$ 分为 $`c\le z_0,c>z_0`$。第一支用 $`\mu_{>y}*1=\mathbf{1}_{\{1\}}-\mu_{\le y}*1`$，其中 $`\Lambda_{\le z_0}(n)=0`$ 因 $`n>X>z_0`$。第二支合并 $`d=c r`$。这逐个给出 (2.1) 的三项，$`d`$ 只须 $`>z_0`$，中间带根本没有第二道下限。每个 $`d`$ 的 $`c`$ 权不超过 $`\sum_{c\mid d}\Lambda(c)=\log d`$。

对 Type II 先在 $`y,z_0`$ 处切齐，使用半开、互不相交、比例至多 $`1+\xi,\ \xi=L^{-H'}`$ 的乘积格，$`O(L^{2H'+2})`$ 个。接触任一曲线 $`bd=t\asymp X`$ 的盒全部满足 $`(1+\xi)^{-2}t\le bd\le(1+\xi)^2t`$。只在两条合并的边界带计错一次，不逐盒乘损失。每个 $`n`$ 至多 $`\tau(n)`$ 个 $`b`$，每个表示权至多 $`O(L^2)`$，故**转换前 $`k=2`$ 足够**，包括内层 $`\lambda_\ell`$。转换后逐 $`b`$ 粗用 $`r_2(b)r_2(d)`$ 计会给 $`k=3`$，也足够。实际上 $`\sum_{bd=n}\tau(b)\tau(d)=\tau_4(n)\le\tau(n)^3`$。取 $`H'`$ 压倒前式的固定损失，再定盒内节省。对 Type I 单独光滑 $`n`$ 端点，第一项及第二项总绝对系数均至多 $`\log(2X)\tau(n)`$，同一 $`k=2`$ 有效。无需在光滑边界内重建精确 Vaughan 等式。

### 2.2　四个有向分解和一个真正的反例

若 $`u=\ell+im\ne0`$ 的两坐标互素，则惰性有理素数不整除 $`u`$，$`(1+i)^2\sim2`$ 不整除 $`u`$，分裂 $`p=\pi\bar\pi`$ 的两支不能同时出现。给定有序 $`bd=Nu`$，每个分裂或分歧素数在 $`b`$ 中的赋值唯一决定 $`z`$ 上的对应幂，剩余归 $`\bar w`$。选定生成元后恰有 $`(\varepsilon z,\varepsilon w)`$ 四对，作用自由。单位因子 $`b=1`$ 或 $`d=1`$ 仍如此。$`b=d`$ 没有无序交换除二，公因子只是同一支的幂被分割。若 $`2\mid Nu`$，唯一 $`1+i`$ 只能归一边。两因子均本原，因为有理素数整除任一个就整除 $`u`$。此论证不要求 $`\ell`$ 为素数，只要求 $`u`$ 本原。

**反向为什么也本原。** 在 (2.2) 的实际范围 $`\ell=z\cdot w`$ 为保留的大素数，$`0<Nw\ll X^{1-\alpha}<\ell^2`$。若 $`u=z\bar w`$ 非本原，则某个有理素数整除 $`\Re u=\ell`$，故它只能是 $`\ell`$，且 $`\ell^2\mid Nz\,Nw`$。由 $`\mu(Nz)\ne0`$ 得 $`\ell\mid Nw`$。若惰性则 $`\ell\mid w`$，故 $`Nw\ge\ell^2`$，矛盾。**分裂情形仅凭此大小比较不够。** 若 $`\ell\mid m`$，写 $`u=\ell(1+it)`$，则 $`1+t^2\ll L^{2H}`$。由 $`Nw\mid\ell^2(1+t^2)`$ 只能推得 $`Nw=\ell s`$，$`s\mid1+t^2`$，这允许分裂两支分居两因子。为了作逐项排除，只须 $`\alpha>1/2`$。在全模数参数中有更强的 $`\alpha>1/2+\theta`$，于是

```math
Nw\ll X^{1-\alpha}<\sqrt X L^{-H}<\ell
```

对充分大 $`X`$ 成立，直接排除了 $`\ell\mid Nw`$，同时覆盖 2。所谓小分裂素数两支分居必使 $`p\mid u`$，因而 $`p\mid\ell`$，不可能是小素数。仅假定 $`0<\alpha<1/2`$ 时结论会失效，例如取任意大分裂素数 $`\ell=\pi\bar\pi`$，$`z=w=\pi,\ m=0,\ X\asymp\ell^2`$，则 $`Nw=\ell`$，两因子均本原且 $`\mu(Nz)=-1`$。非轴例取 $`z=(1+i)\pi,\ w=\pi`$，则 $`u=\ell(1+i)`$，$`Nz=2\ell`$。

**素数幂反例的严格尺度。** 取任意充分大的 $`p=1\bmod4,\ p=\pi\bar\pi`$。在 $`1\le r<p`$ 中可取 $`p^2+r^2`$ 平方自由。2 的平方不整除，惰性素数不整除，$`p\nmid r`$。每个别的奇分裂素数 $`s\le\sqrt2 p`$ 至多排除 $`2(p/s^2+1)`$ 个 $`r`$，总数至多 $`2p\sum_{n\ge5}n^{-2}+O(\pi_{\mathbb P}(\sqrt2 p))<p-1`$，其中 $`\pi_{\mathbb P}`$ 是素数计数函数。令 $`z=\pi(p+ir),w=\pi`$。则 $`Nz=p(p^2+r^2)`$ 平方自由，$`Nw=p,\ z\bar w=p^2+ipr`$。取 $`X=p^4,\ \ell=p^2`$ 满足大坐标截断，$`A^2\asymp X^{3/4}, B^2=X^{1/4}`$，可取 $`\alpha=5/8,\ 0<\beta<1/4`$。$`w`$ 本原，$`u`$ 非本原。故先删高次幂有实质内容。

即使不使用反向排除，非本原误差也可独立支付。$`\ell\mid m`$ 时 $`m=t\ell,\ \lvert t\rvert\ll L^H`$，表示总数 $`O(\sqrt X L^H)`$，每表示所有分解至多 $`4\tau_{\mathbb Z[i]}((u))\ll X^\epsilon`$（理想除数数至多 $`\tau(Nu)^2`$）。乘模数个数仍有幂节省。$`m=0`$ 包含在内。

除去四重性后，每盒只须控制下式的四分之一。

```math
C_q=\sum_{w\ {\mathrm{primitive}}}\beta(w)
      \sum_z\alpha(z)\lambda(z\cdot w)\mathbf{1}_{Nz\,Nw\equiv a_q(q)},
\qquad AB\asymp\sqrt X,\quad A^2\gg X^\alpha,\quad B^2\gg X^\beta, \tag{2.2}
```

其中 $`\lvert z\rvert\asymp A,\ \lvert w\rvert\asymp B,\ \alpha(z)`$ 如 (1.3)，$`\lvert\beta\rvert,\lvert\lambda\rvert\ll L`$，四重计数因子为 $`1/4`$。Type II 此后对 $`\lambda`$ 只用大小及支持。

在本节 (3.1) 指下面的 Poisson 展开，(3.2) 指其逐模非零频上界。取 $`g`$ 为公共径向光滑权，$`g_\ell(t)=g((\ell^2+t^2)/X)`$，模数上限记为 $`Q`$。

### 2.3　非零频为什么只损失一个平方根

令 $`D=X^{\alpha+\beta}`$。第一项把 $`\log(n/b)=\log(X/b)+\log(n/X)`$ 拆开，后半随光滑权。第二项 $`d=bc`$ 的绝对系数 $`\le\sum_{c\mid d}\Lambda(c)=\log d`$。若 $`(d,q)>1`$ 与单位 $`a_q`$ 矛盾。若 $`(d,\ell)=1`$，则 $`d\mid n`$ 等价于 $`m=\nu\ell\bmod d,\ \nu^2=-1\bmod d`$。根数 $`\rho`$ 可乘，对奇分裂素数所有正次幂为 2，奇惰性素数所有正次幂为 0，$`\rho(2)=1,\rho(2^j)=0\ (j\ge2)`$，$`\rho(1)=1`$。若 $`\ell\mid d`$，真实条件及替换均迫使 $`\ell\mid m`$，每一个替换解仍有 $`d\mid n`$。因此总差每模 $`\ll_\epsilon X^{1/2+\epsilon}`$，由 §2 非本原计数及 $`\sum_{d\mid n}(1+\rho(d))\ll\tau(n)^2`$。必须在 Poisson 之前替换，零频非零频由同一模型计算。$`2\mid q`$ 自动要求 $`d`$ 奇。

设 $`\widehat g(\xi)=\int_\mathbb R g(t)e(-t\xi)\,dt`$。CRT 代表为 $`\nu\ell q\bar q+v d\bar d\bmod dq`$，逆元指另一个模数，模 1 的相位取 1。对平移格用 Poisson 得

```math
\frac1{dq}\sum_{\nu^2=-1(d)}\sum_{k\in\mathbb Z}\sum_\ell
 \lambda_\ell\,\widehat g_\ell(k/(dq))\,e(k\ell\nu\bar q/d)
 \sum_{v^2=a_q-\ell^2(q)}e(kv\bar d/q).
```

相位为正号，因为格的平移与 Fourier 核符号相反。令 $`Y=\sqrt X,\ P_\ell(s)=g((\ell/Y)^2+s^2)`$，附加对数时令 $`g(r)\leftarrow g(r)\log r`$。固定紧支撑离开 $`r=0`$，$`\lvert s\rvert\ll1`$。每阶导数一致为固定对数幂，特别没有 $`1/\sqrt{2X-\ell^2}`$ 端点。于是

```math
\widehat g_\ell(k/(dq))=Y\widehat P_\ell(kY/(dq)),\quad
 \lvert\widehat P_\ell^{(j)}(v)\rvert\ll_{N,j}L^{C_{N,j}}(1+\lvert v\rvert)^{-N},
```

后一式对 $`s^jP_\ell`$ 分部积分。$`T\le d<2T,\ K_0=X^\epsilon Tq/Y`$，尾的归一化绝对和至多
$`O_N(L^{C_N}(1+Tq/Y)X^{-(N-1)\epsilon})`$，由单调积分比较，包括 $`K_0<1`$ 的全尾。所有外层规模均为固定幂，先定 $`\epsilon`$ 再增大 $`N`$ 即可。对 $`r=d/T`$ 插入 $`[1,2]`$ 上为 1 的光滑紧截断，变换
$`r^{-1}\widehat P_\ell(kY/(Tqr))`$。
$`(r\partial_r)^j`$ 只产生有界倍的 $`v^i\widehat P_\ell^{(i)}(v)`$ 及截断导数。故在 $`\log r`$ 上做 Fourier 反演，系数一致 $`\ll L^{C}(1+\lvert t\rvert)^{-2}`$，与 $`d`$ 仅余模一因子 $`r^{it}`$。硬截断 $`d\le D`$ 留在外侧。

以下证明每段长 $`1/(4qT)`$ 的弧内有常数个带重数的点，毋须假设所有点两两隔开。对 $`d>1`$ 的根 $`\nu`$，映射 $`\mathbb Z[i]\to\mathbb Z/d,\ i\mapsto\nu`$ 满射，核为范数 $`d`$ 的主理想。取生成元 $`a+ib`$，则 $`a^2+b^2=d,\ a+b\nu=0\bmod d`$。核含 $`i-\nu`$，故 $`(a,b)=1`$。乘单位使 $`b>0,\ \lvert a\rvert\le b`$（固定破平局规则），所以 $`\sqrt{T/2}\le b\le\sqrt{2T}`$，$`(b,d)=1`$。写 $`b\nu+a=kd`$，则

```math
\frac{\nu}{d}=\frac{k}{b}-\frac{a}{bd},\qquad ka=1\bmod b.
```

后一式由 $`a\equiv ka^2\bmod b`$ 得到。因此距既约分数 $`k/b`$ 至多 $`1/T`$。不同既约分数模 1 的圆距至少 $`1/(2T)`$，同一分数固定 $`b`$ 和 $`a\bmod b`$，在 $`[-b,b]`$ 中至多三种，且各自唯一确定 $`d,\nu\bmod d`$。$`b=1`$ 也按此读，$`d=1`$ 另加一个。将新点 $`x_{d,\nu}=\nu\bar q/d\bmod1`$ 乘 $`q`$，原短弧映为至多 $`1/(4T)`$ 的弧，像为 $`\nu/d`$。扩大两侧各 $`1/T`$ 后仅含 $`O(1)`$ 个所述分数，扩大后弧长至多原单位圆的 $`9/(4T)`$，由间距至多容纳 6 个分数，故含特殊点至多 $`3\cdot6+1\le25`$ 个标签。这里没有用独立于 $`q`$ 的新点间距。

对任意多项式 $`S(t)=\sum_{n\le N}c_ne(nt)`$，每点取长 $`\delta=1/(4qT)`$ 的中心弧。局部均值加变差给

```math
\sum_{d,\nu}\lvert S(x_{d,\nu})\rvert^2
 \ll\delta^{-1}\int \lvert S\rvert^2+2\int\lvert SS'\rvert
 \ll(qT+N)\sum\lvert c_n\rvert^2
```

因为弧覆盖重数有界且 $`\lVert S'\rVert_2\le2\pi N\lVert S\rVert_2`$。任意子族同样适用。

正负 $`k`$ 分开，吸收可积的 Mellin 包络后，对 $`d_0\in(\mathbb Z/q)^\times`$ 令

```math
c_{n,d_0}=\sum_{k\ell=n}a_{k,\ell}
 \sum_{v^2=a_q-\ell^2(q)} e(\pm k\bar d_0v/q),\qquad \lvert a_{k,\ell}\rvert\ll_{\log}1 .
```

$`1\le k\le K_0,\ell\ll Y`$，故 $`n\ll K_0Y`$。按乘积分解 CS 付 $`\max_{n\ll K_0Y}\tau(n)\ll X^{O(\epsilon)}`$，而

```math
\sum\lvert c_{n,d_0}\rvert^2\ll X^{O(\epsilon)}K_0(1+Y/q)
                  \sum_{b\bmod q}\rho_b^2\ll X^{O(\epsilon)}K_0Y.
```

全体 $`(d,\nu)`$ 至多 $`O(T)`$ 个（上述核生成元即给平面格点计数）。一次 CS 后按 $`d_0`$ 分开用刚证的大筛。令 $`N\asymp K_0Y`$，得到

```math
X^{O(\epsilon)}\frac{Y}{Tq}
 \sqrt T\,\sqrt{q(qT+N)N}
 \ll X^{O(\epsilon)}Y\sqrt{qT}.
```

因 $`N\asymp X^\epsilon Tq`$，这个 $`\sqrt q`$ 来自对 $`d_0`$ 分组后的平方和。对 $`T`$ 倍增求和、再对模数求和为 $`X^{O(\epsilon)}\sqrt{DX}Q^{3/2}`$，故 (I) 正确。独立于所选 $`a_q`$。

这里仅有一个 $`q`$ 来自 $`d_0`$ 的数目，绝无按 $`(v,\ell\bmod q)`$ 再三角求和的损失。于是总非零频 $`\ll X^{O(\epsilon)}Q^{3/2}\sqrt{DX}`$，所需约束为

```math
3\theta+\alpha+\beta<1. \tag{I}
```

### 2.4　零频和没有被截断破坏的 Euler 因子

对连续变量 $`v=\ell^2+t^2\asymp X`$，需计算

```math
\sum_{\substack{b\le y\\ (b,q)=1}}\frac{\mu(b)}{b}
 \left[\rho(b)\log(v/b)
 -\sum_{\substack{c\le z_0\\ (c,q)=1}}\frac{\Lambda(c)}c\rho(bc)\right].
```

置 $`\rho(b)=\#\{\nu\bmod b:\nu^2=-1\}`$。对 $`c=1`$ 或 $`(c,q)=1,\ c=p^j`$，设

```math
F_{q,c}(s)=\sum_{(b,q)=1}\mu(b)\rho(bc)b^{-s},\quad
 H_q=F_{q,1}=\prod_{p\nmid q}(1-\rho(p)p^{-s}).
```

这是新记号，$`H_q`$ 与 $`H(q,a)`$ 不同。$`c=p^j`$ 时把对应因子换成
$`\rho(p^j)-\rho(p^{j+1})p^{-s}`$。分裂处为 $`2(1-p^{-s})`$，惰性处为零，$`p=2`$ 时 $`j=1`$ 为 1，$`j\ge2`$ 为零。不能把 $`\rho(bc)`$ 当互素乘积。对 $`(\zeta L(\cdot,\chi_4))^{-1}`$ 的比较因子，在分裂处为
$`(1-2p^{-s})/(1-p^{-s})^2`$，惰性处为 $`1/(1-p^{-2s})`$，2 处为 1。替换素数处直接以新因子除当地的倒 $`L`$ 因子，$`\sigma\ge3/4`$ 一致有界。$`p\mid q`$ 的局部费用
$`\le\prod_{p\mid q}(1-p^{-3/4})^{-2}\ll_\epsilon q^\epsilon`$
（大素数各项 $`\le p^\epsilon`$）。故所有这些级数在 1 处为零，包含恒零者。

具体倒函数界可如下推出。对 $`\zeta`$ 先乘 $`(s-1)/(s+2)`$。对 $`L(s,\chi_4)`$ 不改。由 Dirichlet GRH，在以 $`2+it`$ 为心、半径 $`23/16`$ 的圆盘可取解析对数。中心及半径 $`1/2`$ 内由 Euler 乘积为 $`O(1)`$，外圆上对数实部由凸性为 $`O(\log(3+\lvert t\rvert))`$。Borel–Carathéodory 给半径 $`11/8`$ 内对数模的同阶界。对该解析对数用 Hadamard 三圆，到半径 $`5/4`$ 得 $`O(\log^{1-c}(3+\lvert t\rvert))`$ 某 $`c>0`$。还原极点因子，$`\sigma\ge3/4`$（远右用绝对收敛）遂有
$`\lvert F_{q,c}\rvert\ll_\epsilon(q(3+\lvert t\rvert))^\epsilon`$，常数独立于 $`p,j`$。

令 $`Y_1=\lfloor y\rfloor+1/2`$，一般半整数 $`U\ge3/2`$，对未除 $`b`$ 的系数 $`a_b=\mathbf{1}_{(b,q)=1}\mu(b)\rho(bc)`$ 用截断 Perron，起线 $`b_0=1+1/\log(2U)`$，高 $`T=(XU)^{10}`$。有 $`\lvert a_b\rvert\le2\tau(b)`$，误差至多常数倍

```math
\sum_b \lvert a_b\rvert(U/b)^{b_0}\min\{1,(T\lvert\log(U/b)\rvert)^{-1}\}
 \ll_\epsilon U^{1+\epsilon}/T .
```

远离 $`U`$ 用 $`\zeta(b_0)^2`$，近区用 $`\lvert\log(U/b)\rvert\gg \lvert U-b\rvert/U`$ 和半整数调和和。移至 $`3/4`$，无留数，水平段 $`O_\epsilon(U^{b_0}(qT)^\epsilon/T)`$，竖边 $`O_\epsilon(U^{3/4}(qT)^\epsilon\log(2T))`$。在 $`U\ge Y_1\asymp X^\alpha`$ 可用任意小的初始 $`\epsilon`$，或直接取 $`T=U^{10}`$，得到
$`\sum_{b\le U}a_b\ll_\epsilon U^{3/4+\epsilon}q^\epsilon`$。
半整数化覆盖一切实截点。部分求和使 $`F_{q,c}(1)`$ 和 $`-F'_{q,c}(1)`$ 可逐项计算，尾分别
$`\ll_\epsilon q^\epsilon y^{-1/4+\epsilon}(1+\log y)^i,\ i=0,1`$。
因此 上面方括号 中 $`\log v`$ 的系数趋于零，负 $`\log b`$ 项趋于 $`+H'_q(1)`$，每个 $`c`$ 项趋于零且 $`\sum_{c\le z_0}\Lambda(c)/c\ll L^2`$。总误差 $`O(y^{-1/4}X^{O(\epsilon)})`$ 一致于 $`v\asymp X`$。

由 $`(1/\zeta)'(1)=1`$ 及固定 $`\chi_4`$ 的自然次序 Euler 极限，

```math
H'_q(1)=\prod_{p\mid q}(1-1/p)^{-1}
 \prod_{p\nmid q}\frac{1-\rho(p)/p}{1-1/p}
 =\frac q{\varphi(q)}\Psi(q).
```

两乘积需按同一截点取极限。2 不整除 $`q`$ 时局部比为 1，整除时删因子给 2。乘回 $`q^{-1}\sum_\ell\lambda_\ell\rho_\ell(q,a)\widehat g_\ell(0)`$ 后，系数误差每模 $`\ll_{\log}(X/q)y^{-1/4}X^{O(\epsilon)}`$，用 $`\sum_{\ell\ll Y}\rho_\ell\ll_{\log} Y`$。因 $`\alpha>0`$ 可求和。

$`G(u)=\int g((u^2+t^2)/X)\,dt`$ 有 $`\lVert G\rVert_\infty\ll Y,\ \int\lvert G'\rvert\ll_{\log}Y`$，后式直接对 $`(2u/X)g'`$ 在 $`O(Y)^2`$ 盒中积分。端点跳跃和 $`1/\log u`$ 权只增加同阶变差。用 Dirichlet GRH 的标准显式公式推论

```math
\sum_{n\le t}\Lambda(n)\chi(n)
 =\mathbf{1}_{\chi=\chi_0}t+O(\sqrt t\,\log^2(2qt)),\quad t\ge2
```

（本原化删去的素数幂 $`O(\log(2q)\log(2t))`$）。若改用素数和，高次幂总量 $`O(\sqrt t\log^2(2t))`$。保留区间内 $`\ell\mid q`$ 不可能，端点延拓只对主积分做。部分求和每单位类误差 $`\ll_{\log}X^{3/4}`$。乘 $`\Psi(q)S_q(a)/\varphi(q)`$ 的尺度后每模仍 $`\ll_{\log}X^{3/4}`$。

更精确地 $`T_\chi=\sum_b^*\rho_b\bar\chi(b)`$。在单位群上 $`\sum_\chi\lvert T_\chi\rvert^2=\varphi(q)\sum_b^*\rho_b^2`$，故 $`\sum_\chi\lvert T_\chi\rvert\le\varphi(q)(\sum_b^*\rho_b^2)^{1/2}`$。乘 $`\Psi(q)/\varphi(q)^2`$ 得每模 $`O_\epsilon(X^{3/4}q^{-1/2+\epsilon}L^{O(1)})`$。只有这个素数求和步骤可单独到 $`\theta<1/2`$。模 5 二次特征在 $`a=1`$ 得 2，圆锥每个点有 $`5^{k-1}`$ 个提升，诱导特征和精确为 $`2\cdot5^{k-1}`$。逐诱导特征的平方根界因而不成立。

主项恰为 $`H(q,a)\int_{u>0}G(u)\,du=(\pi/2)H(q,a)\int_0^\infty g(v/X)\,dv`$，因为极角长 $`\pi`$，$`v=r^2`$ 时 $`r\,dr=dv/2`$。小 $`u`$ 带面积 $`O(XL^{-H})`$，乘 $`H(q,a)`$ 后可求和。径向过渡带同理。

## 3　保同余直线平均与三区间 Type II

### 3.1　守恒、交换与平方的次序

本节要对每个公共矩形证明 $`\sum_{q\sim R}\lvert C_q\rvert\ll_j A^2B^2L^{-j}`$。固定 $`j>0`$，以下每一次要求任意对数节省，均可先预留矩形总数和外层求和所需的精度。

以下 $`\alpha`$ 作函数时指同一有界环带系数，所有模数共享。先对 $`(q,w)`$ 做 CS 得第一平方和 $`O_{\log}(RB^2)`$，第二因子的平方目标为 $`A^4B^2/R`$。逐 $`w`$ 由 (1.1) 有 $`O_{\log}(A^2/q)`$ 点，平方求和正好到目标量级，无节省。对角 $`O_{\log}(A^2B^2)`$。

先以相位把各 $`C_q`$ 变为绝对值。去掉 $`(Nw,q)>1`$，其余固定 $`w`$ 只取 $`N\gamma=a_q/Nw\bmod q`$ 的类。每个 $`\gamma`$ 的 $`\ell`$ 在长度 $`O(AB)`$ 的支撑里且 $`\ell=\gamma\cdot w\bmod q`$，至多 $`1+O(AB/q)\ll AB/q`$ 个。于是 CS 给

```math
(\sum_q\lvert C_q\rvert)^2\ll_{\log}
 RB^2\cdot q\cdot (AB/q)\ \mathcal D=RAB^3\,O_{\log}(\mathcal D),
\quad
 \mathcal D=\sum_{q,w,\gamma}^{\mathrm{adm}}\sum_{\ell\in\mathbb Z}
 \left\lvert\sum_{z=\gamma(q),\,z\cdot w=\ell}\alpha(z)\right\rvert^2 .
```

第二因子扩到所有 $`\ell`$ 是正项放大。记上式为 (4.1)。目标 $`\mathcal D\ll_j A^3B L^{-j}/R`$，对角与尺度之比 $`O_{\log}(RB/A)`$。这是上界比较，不能对任意稀疏系数声称下界。

将原法向 $`w_{\mathrm{old}}`$ 旋转为 $`w=iw_{\mathrm{old}}`$。原始性给整数核 $`\mathbb Z w`$，两点差 $`k w\in q\mathbb Z^2`$ 当且仅当 $`q\mid k`$，因为存在整数 $`r,s`$ 使 $`rw_1+sw_2=1`$。允许一个坐标与 $`q`$ 有公因子，若两坐标有共同非平凡因子则已经违反原始性。$`Nw`$ 不可逆时整条为零。每非空类线是某点加 $`\mathbb Z qw`$。与 $`\lvert z\rvert\ll A`$ 相交的下标区间长度 $`O(1+A/(qB))=O(K)`$，其中 $`K=A/(RB)\gg X^{c_0}`$。

取固定非负 $`C_c^\infty`$ 函数在所需内区间为 1，令 $`p_k=\psi(k/K)/\sum_n\psi(n/K)`$。分母 $`\asymp K`$。在全整数线上将序列补零，$`b_j=\sum_kp_k a_{j+k}`$ 支撑长 $`O(K)`$，逐项换元有 $`\sum b_j=\sum a_j`$。所以 $`\lvert\sum a_j\rvert^2\le CK\sum\lvert b_j\rvert^2`$。卷积后不能再裁到原环带。该证法允许任意复号。令

```math
M_{qw}(z)=\mathbf{1}_{NzNw=a_q(q)},\quad P_{qw}f(z)=\sum_k p_k f(z+kqw),\quad
 T_{qw}=M_{qw}P_{qw}^*P_{qw}M_{qw}.
```

因 $`N(z+kqw)-Nz=2kqz\cdot w+k^2q^2Nw`$，掩码与 $`P,P^*`$ 交换，即 $`[P_{qw},M_{qw}]=0`$，$`T=P^*PM`$，且为正半定收缩。于是

```math
\mathcal D\le CK V(\alpha),\quad V(f)=\sum_{q,w}\lVert P_{qw}M_{qw}f\rVert_2^2,\qquad
 RAB^3 K=A^2 B^2 .\tag{4.2}
```

故 $`V(\alpha)\ll_j A^2B^2 L^{-j}`$ 足够。离散差分满足 $`\sum\lvert\Delta^j p_k\rvert\ll_j K^{-j}`$，乘 $`(1-e(t))^j`$ 即得
$`W(t)=\lvert\sum_kp_ke(kt)\rvert^2\ll_j(1+K\lVert t\rVert)^{-j}`$。对角和边界均未偷减。

若删 $`\tau(q)>L^{C_{\mathrm{cut}}}`$ 或 $`r_2(Nw)>L^{C_{\mathrm{cut}}}`$，由一阶除数矩和 $`\sum_{n\ll B^2}r_2(n)^2\ll_{\log}B^2`$，坏模数、坏方向分别 $`\ll R L^{O(1)-C_{\mathrm{cut}}}, B^2 L^{O(1)-C_{\mathrm{cut}}}`$。每对 $`(q,w)`$ 在 $`C_q`$ 中绝对费用及在 $`V(\alpha)`$ 中费用均 $`\ll_{\log} A^2/q`$，后一式用收缩。故可在 (4.1) 前直接删，亦可在其后对坏对先用 $`\mathcal D_{\mathrm{bad}}\le CK V_{\mathrm{bad}}`$ 再删，此时要支付平方根的损失。不能在改为任意带限 $`f`$ 后援引相同的支撑计数。好方向有

```math
\#\{w:Nw=s\bmod h\}\le L^{C_{\mathrm{cut}}}(1+O(B^2/h))\tag{4.3}
```

因为可能的整数范数仅这么多。这一界不用 $`s`$ 为单位。

### 3.2　环面上的等距分解

记 $`F_f(t)=\sum_z f(z)e(z\cdot t)`$，$`F=F_\alpha`$。取 $`t,\tau\in\mathbb T^2=\mathbb R^2/\mathbb Z^2`$，实数两侧的双竖线表示距最近整数的距离。

概率 Haar 测度，正号 Fourier 变换。对有限支撑 $`f`$，写 $`t=(\tau+j)/q`$ 遍历 $`q^2`$ 个原像，则

```math
f_{\gamma,q}(\tau)=q^{-2}\sum_{qt=\tau}e(-\gamma\cdot t)F_f(t)
 =\sum_{n\in\mathbb Z^2}f(\gamma+qn)e(n\cdot\tau).
```

根正交给 $`\sum_\gamma\lvert f_{\gamma,q}\rvert^2=q^{-2}\sum_{qt=\tau}\lvert F_f(t)\rvert^2`$。各原像偏导 Jacobian 为 $`q^{-2}`$，故 $`\int q^{-2}\sum_{qt=\tau}G(t)d\tau=\int G(t)dt`$。$`P`$ 在该类上乘 $`\sum p_k e(-k\tau\cdot w)`$，模方为 $`W`$。所以

```math
V(f)=\sum_q\int\sum_w W(\tau\cdot w)
       \sum_{N\gamma=a_q/Nw(q)}\lvert f_{\gamma,q}(\tau)\rvert^2\,d\tau . \tag{4.4}
```

对任意 $`f\in\ell^2`$，投影到各类、卷积和掩码有界，$`\sum T_{qw}`$ 是有限个收缩之和。上面从 $`F_f`$ 到所有 $`f_{\gamma,q}`$ 的映射按积分恒等式等距，有限支撑逼近即证 (4.4)，恒等按几乎处处代表解释。原像零测集在乘 $`q`$ 后仍为零测集。部分原像相当于先将 $`F_f`$ 乘可测指示函数，等式在对应子和成立，不意味着不同子和在受限 $`\gamma`$ 上正交。

记组系数 $`b`$ 为受限被积量相对 $`q^{-2}\sum_{\mathrm{group}}\lvert F_f(t)\rvert^2`$ 的上界。无分组时，$`m_0`$ 个方向有 $`b\le m_0`$，先定 $`\gamma`$ 再用 (4.3) 则 $`b\ll_{\log}1+B^2/q`$。在 $`\tau=r/d+\epsilon_\tau`$ 附近取相同实提升，$`\gcd(r_1,r_2,d)=1`$。每个 $`t=t_0+\epsilon_\tau/q`$ 满足 $`qt_0=r/d\bmod1`$。在群 $`\mathbb T^2`$ 中取阶得
$`d=u/(u,q),\ u=\operatorname{den}(t_0),\ h=(u,q),\ (d,q/h)=1`$。
同一 $`h`$ 的中心差同时被 $`q,dh`$ 杀掉，故被 $`h`$ 杀掉。至多 $`h^2`$ 个。先用 $`\lvert\sum_h f^{(h)}\rvert^2\le\tau(q)\sum_h\lvert f^{(h)}\rvert^2`$，损失固定。组内去掉公共相位后是模 $`h`$ 的不同二维频率。因而

```math
\sum_{\delta\bmod h}\lvert f_{\delta,q}^{(h)}\rvert^2
     = h^2q^{-4}\sum_{\mathrm{group}}\lvert F_f(t)\rvert^2 .
```

对每个固定 $`w`$，每个 $`\delta`$ 在受限 $`\gamma`$ 上有 $`O_{\log}(q/h)`$ 个提升。**直接相乘**给

```math
b\ll_{\log}\frac{q}{h}\frac{h^2}{q^2}m_0=\frac{h m_0}{q}. \tag{4.5+}
```

若先固定 $`\delta`$，$`N\delta`$ 必为单位且 $`Nw=a_q/N\delta\bmod h`$，把 $`m_0`$ 换成 $`O_{\log}(1+B^2/h)`$ 得

```math
b\ll_{\log}(B^2+h)/q . \tag{4.6}
```

$`h=1`$ 时单个原像在各类具有相同能量，$`h=q`$ 时只保证 $`m_0`$，两端与公式相符。对数常数的选择见第 3.9 节。

**相干性的检验。** 构造满 $`h\times h`$ 频率簇，取 $`F(t_0+j/h)=e(\delta\cdot j/h)`$ 使全部能量集中到单个 $`\delta\bmod h`$。选择 $`\delta`$ 可提升到圆锥，直接量出 $`b=(h^2/q^2)\#\{\gamma=\delta(h):N\gamma=s(q)\}`$，对奇素幂 $`q=p^k,\ 1<h=p^j\mid q`$ 正好为 $`h/q`$。满簇是在测试组内正交恒等式，未必每点的既约分母都相同。若严格要求 (4.5) 的同组，可令 $`\tau=0`$，只保留 $`t=j'/h`$ 中 $`(j'_1,j'_2,p)=1`$ 的点。这样在给定 $`\delta`$ 上相干的项数为 $`h^2(1-p^{-2})`$，只数这一类的提升就有 $`b\ge(1-p^{-2})h/q`$。这是 (4.5+) 不能再随意去掉 $`h`$ 的测试。

### 3.3　长方向与只用本段的短证明

下文把 $`\lVert\tau\cdot w\rVert\le Z/K`$ 称为共振，第一轮逼近和降分母后的逼近依次记作 (5.2)、(5.4)。假设 $`K\gg X^{c_0}, A\gg R^2X^{c_0}, B\ge RX^\eta`$。取 $`Z=L^{C_1}`$，$`\Delta_0=Z/K`$。非共振用 $`\sup W\ll_j Z^{-j}`$ 乘 (4.3) 即可，因 $`B^2\gg q`$。若每单位 $`s`$ 的共振方向数至多 $`B^2/(qL^C)`$，先定 $`\gamma`$ 再数 $`w`$，归一化即够。反之选一个超标 $`s`$。其模 $`q`$ 解类至多 $`q L^{O(1)}`$，某一类 $`w=v+qj`$ 在边长 $`Y\asymp B/q`$ 的整数方盒中有密度 $`\delta\gg L^{-C-O(1)}`$ 满足 $`\lVert q\tau\cdot j+\tau\cdot v\rVert\le\Delta_0`$。

取 $`M=\lceil10/\delta\rceil`$ 和
$`\mathcal K_M(x)=M^{-1}\lvert\sum_{0\le k<M}e(kx)\rvert^2`$。当 $`M\Delta_0\le1/4`$（幂余量保证），$`\lvert\sin(\pi M x)\rvert/(M\lvert\sin\pi x\rvert)\ge \sin(\pi/4)/(\pi/4)>1/\sqrt2`$。含 $`x=0`$ 取极限。全盒平均 $`\ge M\delta/2\ge5`$，常项 1，其余至多 $`2M`$ 项、权至多 1。故某 $`1\le d<M`$ 的归一化指数和模 $`\gg1/M\gg\delta`$。乘积分离，两因子各 $`\le1`$ 故各 $`\gg\delta`$。几何级数给
$`\lVert dq\tau_i\rVert\ll1/(\delta Y)`$。令 $`q\tau=r/d+\epsilon,\ \lambda=\max_i\lvert\epsilon_i\rvert\ll1/(d\delta Y)`$。

固定 $`j\bmod d`$ 后有理部分模 1 恒定。在最大斜率方向的每一行，线性余项跨越 $`O(1+\lambda Y)`$ 个整数层。若 $`\lambda>0`$，每层至多 $`1+2\Delta_0/(d\lambda)`$ 个点。乘 $`d^2`$ 类和每类 $`O(1+Y/d)`$ 行，除以盒面积得
$`\delta\ll_{\log}1/Y+\Delta_0/(Y\lambda)`$。
$`Y`$ 为固定正幂以上，第一项可吸收。若 $`\lambda=0`$ 已精确有理。故 $`\lvert q\tau-r/d\rvert\ll_{\log}1/(KY)`$，先除 $`q`$ 再除 $`q`$，保留整数平移，给 $`\tau`$ 中心分母 $`v_0\mid dq`$ 和 $`t`$ 中心分母 $`u\mid dq^2`$，误差各为 $`O_{\log}(1/(KB))`$、$`O_{\log}(1/A)`$。若就此停止，最小 $`m`$ 使 $`u\mid dm^2`$ 为 $`\prod p^{\lceil (v_p(u)-v_p(d))_+/2\rceil}\ge\sqrt{u/d}`$，所有可用 $`q`$ 为其倍数。按 $`u\asymp U`$ 共线间距计得 $`O_{\log}(U^{-1/2}+U^{3/2}/A)`$，确实另需 $`A\gg R^3 X^{c_0}`$。

现在用第 1.1 节的退化投影二阶矩。先在一个稠密类上找逼近，再回到全部共振点降分母。两次所用的点集不同。

把 $`\tau`$ 中心约为 $`p/v_0`$，$`h=(v_0,q), v_0/h\mid d`$。对原 $`s`$ 的**所有**共振方向，
$`\lVert p\cdot w/h\rVert\le(v_0/h)(\Delta_0+O_{\log}(1/K))\ll_{\log}1/K`$。
模 $`h`$ 投影值至多 $`1+O_{\log}(h/K)`$。由二次矩、提升与盒内计数

```math
B^2/(qL^C)\ll_{\log,\epsilon}
 (B/q)^2(q/h)\{(1+hL^{O(1)}/K)h^{1+\epsilon}\}^{1/2}.
```

约去 $`B^2/q`$ 后得 $`L^{-C}\ll_{\log,\epsilon} h^{-(1-\epsilon)/2}+h^{\epsilon/2}K^{-1/2}`$。先令 $`\epsilon<1/2,\ \epsilon\theta<c_0/2`$，后一项可忽略，故 $`h,v_0`$ 均为对数幂。此时 $`u\mid qv_0`$，同一 $`t`$ 的所有中心分母 $`\ll_{\log}R`$。不同中心至少一个坐标的圆距 $`\gg_{\log}R^{-2}`$，故由 $`A\gg R^2X^{c_0}`$ 唯一。给定 $`u,v_0`$，

```math
\#\{q\sim R:u\mid qv_0\}
 \le\left\lfloor\frac{2R}{u/(u,v_0)}\right\rfloor
 \le 2Rv_0/u .
```

由从 1 开始数倍数，绝无 $`+1`$。所谓比例以 $`R`$ 为分母，首块另付常数。按 (4.4) 换元后每模上界 $`\ll_{\log} B^2/q`$，有限求和与非负积分可交换。同一 $`F`$ 在所有块内取值，故对固定 $`t`$ 累加系数上界，$`u>L^{C'}`$ 给任意节省，小 $`u`$ 用 (1.3) 的积分版。总能量 $`\int\lvert F\rvert^2=\sum\lvert\alpha\rvert^2\ll A^2`$。

若只用长方向，强制 $`\beta>2\theta`$ 即保证 $`B\ge RX^\eta`$。再取 $`\alpha>\max(1/2+\theta,4\theta)`$，与 (I) 联立要求 $`6\theta<1/2,\ 9\theta<1`$。反过来给两个下界各加足够小的正数即可。这就独立给出 $`\theta<1/12`$。为了省掉 $`\beta>2\theta`$，还要处理比模数短的方向。

### 3.4　中方向的格子和有理中心

以下严格余量可同时取到。令 $`\eta>0`$ 充分小，使 $`\beta/2>10\eta,\ \alpha-1/2-\theta>10\eta,\ \alpha/2-2\theta>10\eta,\ 1/2-4\theta>20\eta`$。由 $`AB\asymp\sqrt X`$ 得 $`K\gg X^{10\eta}`$、$`A\gg R^2 X^{10\eta}`$。当 $`B\le R X^\eta`$，另有 $`A\gg R^3X^{19\eta},K\gg RX^{18\eta}`$。在 $`B>\sqrt R X^\eta`$ 时 $`B^2/q\gg X^{2\eta}`$，故可由 (4.3) 删远带，且若总共振数 $`m_0<B^2/(qL^C)`$ 则已够。余下 $`m_0>2`$。

以下最大行列式的计数和逼近式依次记为 (6.1)、(6.2)。对所有保留的本原方向统一数共振（允许包含无贡献的非单位范数方向）。$`Z/K<1/2`$ 使最近整数 $`n_w`$ 唯一。变换矩阵的三行是 $`(1/B,0,0),(0,1/B,0),(K/Z)(\tau_1,\tau_2,-1)`$，绝对行列式 $`K/(ZB^2)`$。这里及以下用初等事实，若 $`r`$ 维格在固定球内有 $`r`$ 个独立向量，按这些向量张成的子格基本平行体舍入实坐标，原格覆盖半径 $`\le\frac12\sum\lvert v_i\rvert=O_r(1)`$。球内格点对应的 Voronoi 胞除边界外不交，体积各为格行列式，均在固定扩大球内，故点数 $`O_r(1/\det\Lambda)`$。不要求这些向量是整基。

若秩三，必有 $`m_0\ll ZB^2/K`$，与 $`K\gg R X^{18\eta}`$ 冲突。若 $`w`$ 的投影共线，原始整数向量只有一对相反向量，最近整数又唯一，与 $`m_0>2`$ 矛盾。这同时排除秩一和竖直平面。故是投影可逆的秩二图 $`n=(r/d)\cdot w`$，由两条独立整数行求得 $`d>0,\gcd(r_1,r_2,d)=1`$。模 $`d`$ 的线性映射满射，核格 $`\mathcal L`$ 指数 $`d`$。取绝对行列式最大的两行 $`w_i`$，值 $`D_*`$。每个 $`w`$ 在此实基中坐标是两个行列式比，均 $`\le1`$（绝对值）。变换后 $`\mathcal L`$ 行列式 $`d/D_*`$，含两个标准基向量。故

```math
m_0\ll D_*/d,\quad d\ll B^2/m_0\ll qL^C,\quad
 \lvert\tau-r/d\rvert\ll \frac{BZ}{K D_*}
 \ll \frac{q L^{O(1)}}{dBK}.
```

最后一式为逆矩阵每项 $`O(B/D_*)`$ 乘两个误差。除以 $`q`$ 得
$`\operatorname{dist}(t,t_0)\ll_{\log} R/(Ad)`$。这个 $`d^{-1}`$ 在后面保留。

先按 $`h\mid q`$ 在平方内拆开，使用 (4.3) 与组内松界，组相对 $`B^2/q`$ 的系数上界 $`\ll_{\log}\min(1,h^2/d)`$。由 (4.5+) 可改成 $`\ll_{\log}\min(1,h/d)`$。核验原式可仍取 $`d\le h^2 L^{C_2}`$，其余直接省。设 $`d\asymp D_0,h\asymp H_0`$。固定 $`t`$，选择距它最近的局部实提升。候选中心在半径 $`\rho\ll_{\log}R/(AD_0)`$ 的盘内，分母 $`\le U=4D_0H_0`$。三个非共线有理点面积由齐次行列式至少 $`1/(2U^3)`$，而盘内至多 $`2\rho^2`$。

```math
\rho^2U^3\ll_{\log}R^2D_0H_0^3/A^2
 \ll_{\log}R^6/A^2=o(1).
```

于是共线。间距至少 $`U^{-2}`$，故点数
$`\le 1+2\rho U^2\ll1+L^{O(1)}RD_0H_0^2/A`$，即 (6.3)。给定中心，$`u=dh\ll H_0^3 L^{C_2}`$，至多 $`\tau(u)\ll_\epsilon L^{O(1)}H_0^{3\epsilon}`$ 个可能的 $`h`$。每个 $`q`$ 必为 $`h`$ 的倍数，比例 $`\le2/h`$。因此总比例

```math
\ll_\epsilon L^{O(1)}H_0^{3\epsilon}
 \big(H_0^{-1}+R D_0H_0/A\big).
```

取 $`3\epsilon<1/2,\ 3\theta\epsilon< 10\eta`$ 便使第二项有幂余量。第一项对 $`H_0>L^{C_3}`$ 如需。小 $`H_0`$ 时 $`d,h`$ 都是对数幂。若 $`m_0<B^2L^{-C_4}`$ 则原 $`h^2m_0/q`$ 够用，否则 $`D_*\gg m_0d`$ 给 $`\lvert\tau-r/d\rvert\ll_{\log}1/(BK)`$，除 $`q`$ 后半径 $`\ll_{\log}1/A`$，用 (1.3)。

**可测性。** 固定 $`X`$ 后仅有有限个方向及模数，取半开环面代表，最近整数、指示函数与整数基的选择（平局按字典序）均为 Borel 函数。对同一 $`(q,\tau)`$ 先决定全体共振集及其 $`m_0,d`$，再定各个原像的 $`h`$。$`h`$ 组拆开已经支付 $`\tau(q)`$。随后分块是非负积分按指示函数分解，取半开倍增区间即可。改变 $`m_0`$ 门槛不改变既选中心。在每一块 $`q^{-2}\sum_{qt=\tau}`$ 经换元成为 $`\int\lvert F(t)\rvert^2`$ 乘对应指示函数，固定 $`t`$ 后用候选中心的并上界只会多计。即使再按 $`m_0`$ 倍增也仅有 $`O(L)`$ 块。不能在不同 $`q`$ 上把 $`F`$ 换成不同权后沿用这一步。

**面积门槛的检验。** 共线极端可取 $`(1/n,0)`$ 的连续 $`n\asymp U`$，步长约 $`U^{-2}`$。非共线临界构造取 $`M\ge3`$ 和齐次行
$`(1,M,M^2+1),(1,M+1,M^2+M+1),(1,M,M^2+2)`$。
行列式为 1，面积恰 $`1/(2u_1u_2u_3)`$。第二坐标前两点之差约 $`M^{-4}`$，另两种主位移约 $`M^{-3}`$，整体直径 $`O(U^{-3/2})`$。将半径连续缩放跨越 $`\rho^2U^3\asymp1`$，即可看出 $`\rho^2U^3<1/4`$ 时不出现非共线三元组。出现三角形时不得继续套 (6.3)。

### 3.5　短方向的覆盖引理

现在 $`B\le\sqrt R X^\eta`$，所以 $`K\gg R^2 X^{18\eta},\ A\gg R^{7/2}X^{19\eta}`$，且 $`B\gg X^{10\eta}`$。记 $`Z_+=X^{\eta/4}`$。下面的覆盖证明对 $`Z`$ 或 $`Z_+`$ 同时成立，统一记作 $`Z_0`$。

若 $`t\in\mathbb T^2`$ 对至少 $`B^2/L^{C_5}`$ 个 **不同原始** $`w`$ 各有某个 $`q_w\sim R`$ 使
$`\lVert q_w t\cdot w\rVert\le Z_0/K`$，则

```math
\lvert t-p/u\rvert\le Z_0 L^{O(1)}/A,\qquad u\le 2R X^{2\eta} . \tag{7.1}
```

取 $`t`$ 的固定实提升。重复模数不增加方向数。对每个所选 $`w`$ 只留一个见证 $`q_w`$，令 $`y_w=n_w/q_w,\ \lvert t\cdot w-y_w\rvert\le\Delta=Z_0/(RK)`$。设 $`H=\lfloor X^{\eta/2}\rfloor`$，把 $`\lvert w\rvert\ll B`$ 装入 $`O((B/H)^2)`$ 个每边恰 $`H`$ 个整数的格盒。至少一盒有 $`\delta H^2`$ 点，$`\delta\gg L^{-C_5}`$。按**原始**行列点数各删少于 $`\delta H/4`$ 的行、列上的点，两类合计至多一半。后面求直线仍用删前的稠密行列，每条均有至少三点。

对一行中三个不同 $`j`$，行列式 $`\det(1,j,y_j)`$ 乘三个标签分母后为整数。减掉实仿射函数的一列后，按列展开得绝对值 $`\le6H\Delta`$。而 $`6H\Delta(2R)^3\ll H Z_0 R^2/K=o(1)`$。故每个三元组精确共线。横坐标从盒边算起，任取两点解得 $`y_j=(aj+b)/U`$，可令 $`U>0,\ (a,b,U)=1`$，因初始公分母可取 $`q_1q_2\lvert j_1-j_2\rvert`$，故 $`U\le4R^2H`$。斜率与 $`t_1`$ 相差至多 $`2\Delta/\lvert j_1-j_2\rvert\le2\Delta`$。列方向同理给 $`t_2`$。

若 $`g\mid U,\ g\mid aj+b`$，则任一整除 $`a,g`$ 的素数亦整除 $`b`$，矛盾。所以 $`(a,g)=1`$，允许的 $`j`$ 全在一个模 $`g`$ 类内。令 $`g_j=(aj+b,U)`$。由并上界

```math
\#\{j:g_j>X^\eta\}\le\sum_{g\mid U,g>X^\eta}(1+H/g)
 \le\tau(U)(1+H/X^\eta)=o(\delta H),
```

因为 $`U\le X^{O(1)},\ \tau(U)\ll_\epsilon U^\epsilon`$，选择充分小的固定 $`\epsilon`$。所有行列坏点 $`o(\delta H^2)`$，故存在同时幸存的交点 $`w_*`$。其标签约分母 $`v\le2R`$ 相同，行列分母是 $`vg_1,vg_2`$，$`g_i\le X^\eta`$。两斜率给 $`t_0=p/u`$，
$`u\mid\mathrm{lcm}(vg_1,vg_2)`$，所以 $`u\le 2R X^{2\eta}`$ 且 $`\lvert t-t_0\rvert\le2\sqrt2\Delta`$。此处没有把仿射截距误认成零。对全体所选 $`w`$，

```math
\lvert t_0\cdot w-y_w\rvert\ll B\Delta,\qquad 2Ru B\Delta\ll R X^{2\eta} B Z_0/K=o(1).
```

非零差至少 $`1/(2Ru)`$，故全部相等，包含盒外点。用第 3.4 节的最大行列式论证，环境格取 $`\mathbb Z^2`$ （不同原始向量超过二），有 $`D_*\gg B^2 L^{-C_5}`$，于是

```math
\lvert t-t_0\rvert\ll B\Delta/D_*\ll L^{C_5}Z_0/A.
```

$`a=0`$ 时 $`(b,U)=1`$，没有约分，$`b=0`$ 时仅用 $`(a,U)=1`$，$`a=b=0`$ 迫 $`U=1`$。$`v=1`$ 或 $`U=1`$ 均无反常。见证模数全部相同只会使非零差下界更易满足。原始性用在最后排除一维方向，并未在行列计数中假设各坐标都非零。

### 3.6　先在物理空间用 CRT

$`T=P^*PM`$ 的卷积移位长 $`\ll KqB\ll A`$。每项 $`T_{qw}\alpha`$ 模至多 1，并由交换性支撑在 $`\lvert z\rvert\ll A`$、$`Nz=a_q/Nw\bmod q`$。令 $`G_w=\sum_qT_{qw}\alpha`$。展开模方取绝对值，同一 $`w`$ 的两式相容当且仅当右端在 $`(q,q')`$ 下同余，若相容，交集是模 $`[q,q']`$ 的一个单位范数类。由 $`A\gg R^2`$ 和 (1.1)

```math
\sum_w\lVert G_w\rVert_2^2\ll_{\log} B^2A^2\sum_{q,q'}[q,q']^{-1}
 \ll_{\log}B^2A^2. \tag{7.2}
```

这里只要求上界，无须各个类都有解。不能将这一步的 $`\alpha`$ 换成截频函数。

正号约定下平移的乘子为负号相位，$`P^*P`$ 的乘子正是 $`W(qt\cdot w)`$。对有限支撑 $`\alpha`$，逐点有

```math
\widehat{T_{qw}\alpha}(t)=W(qt\cdot w)\widehat{M_{qw}\alpha}(t).
```

将 $`\lVert qt\cdot w\rVert\le Z_+/K`$ 对 $`q`$ 取并为 $`E_w^+`$。在外部 $`W\ll_N X^{-N}`$，选差分阶 $`>4N/\eta`$。故
$`\sum_w\lVert\mathbf{1}_{(E_w^+)^c}\widehat G_w\rVert_2\ll_N X^{-N}RB^2A`$，逐点若需则将 $`A`$ 换成 $`A^2`$。由刚证的宽窗覆盖，令 $`E^+`$ 为分母 $`\le 2R X^{2\eta}`$、半径 $`C Z_+L^{C_5}/A`$ 的盘并，常数取足。外部每点至多在 $`B^2L^{-C_5}`$ 个 $`E_w^+`$ 内。点上对 $`w`$ 做 CS，再对 $`t`$ 做 CS，得

```math
\lvert\langle\alpha-f^+,\sum_wG_w\rangle\rvert
 \le O_N(X^{-N})+\lVert F\rVert_2\left(B^2L^{-C_5}\sum_w\lVert G_w\rVert_2^2\right)^{1/2}
 \ll_{\log}A^2B^2 L^{-C_5/2},
\quad \widehat f^+=\mathbf{1}_{E^+}F.
```

这里尾界可重命名 $`N`$。$`f^+\in\ell^2,\ \lVert f^+\rVert_2\le\lVert\alpha\rVert_2`$，通常不紧支撑。由第 3.1 节的等距延拓，(4.4) 原样成立。记 $`S=\sum T_{qw}`$，在直和空间对 $`(PM f)_{q,w}`$ 用 CS 得
$`\lvert\langle f^+,S\alpha\rangle\rvert\le\sqrt{V(f^+)V(\alpha)}`$，这就是 (7.4)。若前一误差为 $`E`$，则 $`V(\alpha)\le2E+V(f^+)`$。没有逆算子或频谱投影与 $`M`$ 交换的假设。

### 3.7　不同像中心的盘、同像合组和第二次缩窄

设 $`U=2RX^{2\eta},\ \rho=C Z_+L^{C_5}/A`$。不同中心距离至少 $`U^{-2}`$，不同的像点距离也至少 $`U^{-2}`$，因乘 $`q`$ 不增分母。$`2q\rho U^2\ll_{\log}R^3 X^{17\eta/4}/A=o(1)`$，故原盘两两不交，**不同像点**的像盘不交。若称所有像互不相交就会出错，$`0`$ 和 $`(1/q,0)`$ 就有相同像。给定 $`\tau`$，相交的像只能具有同一中心 $`r/d`$，这正好允许 (4.5) 分组。取共同的短实向量 $`\epsilon_\tau=\tau-r/d`$，$`\lvert\epsilon_\tau\rvert\le q\rho`$。每一原像的偏差等于 $`\epsilon_\tau/q`$（两者乘 $`q`$ 后的实位移都小于 $`1/2`$）。若 $`\lVert\tau\cdot w\rVert\le Z_+/K`$，则

```math
d\lVert r\cdot w/d\rVert\le U(Z_+/K+O(q\rho B))
 \ll_{\log}RX^{2\eta}Z_+/K=o(1).
```

左端为非负整数，故 $`d\mid r\cdot w`$。宽带以外用 (4.4) 不计范数、$`\sum_{q,w}1\ll RB^2`$ 和 $`X^{-N}`$ 删去。

满秩用指数 $`d`$ 格在尺度 $`B`$ 上的体积界，秩小于二只有至多两个本原向量，故 $`m_0\ll1+B^2/d`$。先用 $`h^2m_0/q`$ 的松界与 (4.6) 作比较。固定 $`t`$ 只有一个中心，故 $`u`$ 固定。不管 $`a_q`$ 如何变化，$`h`$ 占比 $`\le2/h`$，除以 $`B^2/q`$ 的系数上界按 $`q`$ 平均后至多常数与对数倍的

```math
\sum_{h\mid u}\min\{h^{-1}+B^{-2},\ h^2/u+h/B^2\}.
```

$`h\ge u^{1/4}`$ 取首项。$`h<u^{1/4}`$ 时 $`h^2/u\le u^{-1/2}`$，且 $`h\le B`$ 时 $`h/B^2\le1/B`$，$`h>B`$ 时改取首项 $`\le1/B+1/B^2`$。故为 $`O(\tau(u)(u^{-1/4}+B^{-1}))`$。改用 (4.5+) 则直接有

```math
\sum_{h\mid u}\min\{1/h+1/B^2,\ h/u+1/B^2\}
 \le\tau(u)(u^{-1/2}+B^{-2}). \tag{7.5+}
```

两者均可先取小 $`\epsilon`$ 使 $`U^\epsilon/B`$ 有幂余量，再令 $`u>L^{C_6}`$ 给任意节省。上式已含模数比例，不能重复领一次 $`1/h`$。

若 $`u\le L^{C_6}`$，$`h,d`$ 都小。在同一 $`h`$ 组对所有 $`w`$ 由 (4.6) 的相对系数上界为 $`O_{\log}(1+h/B^2)=O_{\log}(1)`$，因 $`B\gg X^{10\eta}`$。对 $`\lVert\tau\cdot w\rVert>L^{C_7}/K`$ 再乘 $`L^{-jC_7}`$，完全没有 $`q/B^2`$。窄带内若 $`m_0<B^2L^{-C_8}`$，相对系数上界 $`\ll_{\log} h^2 L^{-C_8}`$。余下 $`D_*\gg B^2L^{-C_8}`$。已经有 $`r\cdot w/d\in\mathbb Z`$，且 $`\lvert\epsilon_\tau\cdot w\rvert\ll q\rho B\ll_{\log}Z_+/K<1/2`$。故

```math
\lvert\epsilon_\tau\cdot w\rvert=\lVert\tau\cdot w\rVert\le L^{C_7}/K,\qquad
 \lvert\epsilon_\tau\rvert\ll L^{C_7+C_8}/(KB).
```

这是实内积的界。除 $`q`$ 后每个原像进入半径 $`O(L^{C_7+C_8}/A)`$ 的盘。以 (4.6) 计价，用 $`\lvert\widehat f^+\rvert\le\lvert F\rvert`$ 和 (1.3) 得 $`V(f^+)\ll_j A^2 B^2 L^{-j}`$。由 (7.4) 收尾。

### 3.8　消元、去权与逐模上限

对固定共同区间，每个 $`q`$ 独立选极值类，分拆后可给各模不同相位。盒内换元只依赖公共的 $`I_b`$，故满足第 3.1 节的同一系数要求。$`q=1`$ 和所有有界模数在长段。若 Type I 为 $`k\theta+\alpha+\beta<1`$，且 $`\beta>b\theta,\ \alpha>\max(1/2+\theta,4\theta)`$，必要且充分的开条件为

```math
2(k+b+1)\theta<1,\qquad(k+b+4)\theta<1,
```

另加实际用到的几何条件。必要性由代入两个下界，充分性由分别加充分小正数。原中短证明另要 $`8\theta<1`$。长段仅用 (5.2) 时把 $`4`$ 换成 $`6`$。

这里必须用 (5.3)–(5.4) 的降分母。若长段只使用 (5.2) 的共线计数，则将 4 改回 6，在 $`k=3,b=0`$ 时上确界降到 $`1/9`$，绝不能据此写成 $`1/8`$。

| 取法 | $`k,b`$ | $`\theta`$ 上确界 | 极限 $`(\alpha,\beta)`$ |
|---|---|---|---|
| 只用长方向段，旧 Type I | 4,2 | $`1/14`$ | $`4/7,1/7`$ |
| 只用长方向段，(3.2) | 3,2 | $`1/12`$ | $`7/12,1/6`$ |
| 三区间，旧 Type I | 4,0 | $`1/10`$ | $`3/5,0`$ |
| 三区间，长段仅用 (5.2) 的共线计数，(3.2) | 3,0 | $`1/9`$ | $`2/3,0`$ |
| 三区间，长段用 (5.4)，(3.2) | 3,0 | $`1/8`$ | $`5/8,0`$ |

零边缘仅作极限。比如 $`\theta=1/8-\delta`$ 靠近端点时，取 $`\alpha=5/8,\ \beta=\delta`$ 留出 $`2\delta`$ 的 Type I 余量，$`\alpha-(1/2+\theta)=\delta`$。在这个单一 Vaughan 分解中，若想靠减小 $`\alpha`$ 越过最后交点，需要改变直线 CS 的对角约束 $`RB/A`$。一旦线步长大于支撑直径，线平方和完全对角化，对任何非零 $`\alpha(z)`$ 都没有线内抵消。把短 $`d`$ 单独再作 Harman 分解不能改变这条长 $`d`$ 边界，且 $`\beta`$ 已能取任意小正数。这里没有排除改变分解及 CS 对象后可能达到的更大范围。

对局部保留的素数 $`\ell`$ 直接把 $`\lambda_\ell`$ 换成 $`\log\ell/\log\ell=1`$，径向乘 $`1/\log n`$。Type I 在 第 2.3、2.4 节 的两个位置分别使用系数上界和部分求和，Type II 只用 $`\ell`$ 上界。相对尺度上 $`1/\log(Xr)`$ 在紧区间中各阶导数为固定对数幂以内。若用矩形，也可先对径向权作 Stieltjes 分部求和，端点共同，或在盒中冻结，绝对误差由 §2 的全区间界乘 $`O_{\log}(L^{-H'})`$ 控制。高次幂按 §2 去掉。奇素数的高斯分解唯一到单位和共轭，两正坐标不同且恰有一个奇。若无坐标 2，每个符合条件的素数在有符号表示中计两次。坐标 2 的例外每模 $`O(\sqrt X)`$，包括两坐标都是素数者，外层 2 无合格表示。故无权**不同素数**的主项为 $`H(q,a)I(y)/2`$，其中

```math
I(y)=\iint_{u\ge2,\ v\in\mathbb R,\ 3\le u^2+v^2\le y}
       \frac{du\,dv}{\log u\,\log(u^2+v^2)} .
```

延拓到 $`u=2`$ 的缺带因被积函数有界而可控。

**从公共区间到逐模上确界。** 固定 $`\theta<\theta'<1/8`$，略去 $`n\le x(\log x)^{-H_0'}`$ 的总费用用 §2 的短区间估计，取 $`X=x`$ 和 $`\tau^2`$ 上界，再按模数块求和，主项用 $`\sum_q\max_a H\ll(\log x)^{O(1)}`$。选 $`H_0'`$ 足够大。其余倍增块有 $`x^\theta\le X^{\theta'}`$。每个共同上限可用前面任意精度的证明，常数不依上限。取公共网格步长 $`\Delta=x(\log x)^{-M}`$，包含 0 和 $`x`$。对每个 $`q,a`$，两种实际累计和以及各自主项都是非减函数。若 $`s\le y\le t`$ 是相邻格点，记实际值与主项为 $`P,M_q`$，则

```math
\lvert P(y)-M_q(y)\rvert\le\max_{\nu=s,t}\lvert P(\nu)-M_q(\nu)\rvert+M_q(t)-M_q(s).
```

主项增量至多 $`O(H(q,a)\Delta)`$，因面积增量至多 $`\pi\Delta/2`$ 且积分权有界。先选 $`M>J+C_H+3`$，其中 $`\sum_{q\le x^\theta}\max H\ll(\log x)^{C_H}`$，再用精度 $`J+M+3`$ 把所有网格端点的误差相加。这样得到逐模、逐类最大化后仍有任意对数节省，任意两端点区间由作差得二倍上界。直接在 (4.4) 令 $`I_b`$ 随 $`q`$ 改变没有依据。对连续 $`y`$ 严格写 $`\sup`$，整数上限可写 $`\max`$。

除数权最后再加。单位类的实际和与主项都由整盒计数给出 $`O_{\log}(x/q)`$，非单位类单独按第 0 节处理。对 $`\tau(q)\le L^M`$ 预增 $`CM`$ 的精度，其余用

```math
\sum_{q\le x^\theta}\tau(q)^C\mathbf{1}_{\tau(q)>L^M}/q
 \le L^{-M}\sum_{q\le x^\theta}\tau(q)^{\lceil C\rceil+1}/q
 \ll_C L^{O_C(1)-M}.
```

此处先选 $`M`$ 后选网格精度，$`L=\log x`$。

### 3.9　把对数参数按依赖关系排好

**对数常数的无环选择。** 固定目标 $`J,\theta`$ 和内部 $`\theta'`$ 的严格余量，先选网格、下端、小坐标和过渡带，按 §2 确定矩形个数及全部外层损失。再把 (4.2) 目标定为 $`L^{-j_V}`$，$`j_V`$ 大于两倍所需盒内精度加 (4.1) 的固定损失。依次执行下列选择，下面的“损失”均指前一步已固定的对数指数，不含尚未选择的阈值。

- 选 $`C_{\mathrm{cut}}`$ 使两类坏项在 $`V`$ 内小于 $`L^{-j_V-10}`$ 倍尺度。将提升、(4.3)、$`\tau(q)`$ 分组、CRT、所有固定次倍增块数的损失上界统一记为 $`C_*`$。它只依这一截断及基本盒参数。可把 $`C_*`$ 加大到覆盖以下每个单独系数上界的固定前因子。令 $`P=j_V+C_*+20`$。
- 取 $`C_1>P`$ 和方向数门槛指数 $`C>P`$。以 $`Z=L^{C_1}`$ 删远带只用 $`W\ll (1+K\lVert\cdot\rVert)^{-2}`$。长方向由这两个值决定 Fejér 分母和邻域的固定指数 $`P_5`$，包括对 $`v_0`$ 求和的代价。然后取 $`C'>P+2P_5`$。不要把方向除数的截断指数与此处的方向门槛绑定。
- 中方向取 $`C_2>P`$，先定 $`\epsilon`$ 使中方向段的幂损失小于余量。记 (6.3) 以后模数比例的固定对数损失为 $`P_6`$，只用到 $`C,C_1,C_2,C_*`$。令 $`(1-3\epsilon)C_3>P+P_6,\ C_4>P+2C_3+5`$。改善版可少付一个 $`C_3`$。
- 短方向取 $`C_5>2P`$。宽带用实际幂 $`X^{\eta/4}`$，差分阶另选。取 $`\epsilon<1/8`$ 且 $`\epsilon(\theta'+2\eta)<5\eta`$，再取 $`(1/4-\epsilon)C_6>P`$，$`C_7>P,\ C_8>P+2C_6+5`$。重缩时以 (4.6) 先压尾，$`C_8`$ 不反馈到 $`C_7`$。
- 最后取 (1.3) 中 $`D`$ 大于所有小分母和重缩后半径乘 $`A`$ 的对数指数。取点值节省 $`j`$ 使 $`2j>5D+j_V+C_*+20`$，若有其他已固定的有限系数上界先并入 $`C_*`$ 的数值上界再选 $`j`$。按 §1 取 $`H,H'`$ 及分部积分阶数，均为局部新参数，和 §2 的 $`H,H'`$ 没有联立关系。

每一步只用 $`L^C=o(X^\epsilon)`$ 支付严格幂余量。除数函数的 $`X^\epsilon`$ 界未在仅有对数余量的截断中代替固定对数矩。

由此得到定理 A 的高斯情形。还有一处值得回头看。若把紧支撑平滑函数的 Fourier 上界直接换成固定尺度的高斯核，反演会给出原函数的解析延拓。它在开集上为零，故只能恒为零。这里使用可选差分阶数和两次不同宽度的截断，正是为了避免这种替换。

## 4　任意类数的正定对角型

把 $`c_1n=(c_1\ell)^2+Dm^2`$ 写在页边，会发现两个问题。取 $`c_1=2`$ 与大奇素数 $`\ell`$，则 $`\Lambda(c_1\ell)=0`$。而模数若与 $`c_1`$ 不互素，乘后的同余还会丢掉条件。因此要把固定理想从元素中除掉，留下范数恰为 $`n`$ 的理想。本节令 $`P=\operatorname{rad}(2D)`$，$`\ll_L`$ 和 $`\ll_{\log}`$ 同义。

### 4.1　局部算法和非极大整环

以下根数算法也适用于 $`a`$ 非单位的辅助计算。置 $`k=\min(e,v_p(c_2)),\ t=a-c_1 b^2`$。若 $`p^k\nmid t`$，则 $`\rho=0`$。若可除且 $`k=e`$，则 $`\rho=p^e`$。否则

```math
\rho=p^k\,\mathcal R_{p,e-k}\!\left((t/p^k)(c_2/p^k)^{-1}\right),
 \qquad \mathcal R_{p,j}(u)=\#\{y\bmod p^j:y^2=u\bmod p^j\}. \tag{5}
```

设 $`i=\min(v_p(u),j)`$。若 $`i=j`$，根数 $`p^{\lfloor j/2\rfloor}`$。若 $`i<j`$ 为奇数则无根。若 $`i=2l<j`$，根数为 $`p^l`$ 乘单位 $`u/p^{2l}`$ 模 $`p^{j-2l}`$ 的根数。奇素数的单位根数是 $`1+(\frac{u/p^{2l}}p)`$。模 $`2,4,2^r\ (r\ge3)`$ 的单位根数依次为 $`1,\ 2\mathbf{1}_{u/2^{2l}\equiv1(4)},\ 4\mathbf{1}_{u/2^{2l}\equiv1(8)}`$。最后一式可从奇单位群的平方映射得到，或将相差 $`2^{r-1}`$ 的两根配对提升。合数按 CRT 相乘。

主型在 2 的简式为

```math
\begin{array}{cccc}
 &e=1&e=2&e\ge3\\ \hline
 D\text{ 奇}&1&\mathbf{1}_{a\equiv1(4)}
       &2^{2-e}\mathbf{1}_{a\equiv1(4)}\\
 D\text{ 偶且平方自由}&1&1/2
       &2^{2-e}\mathbf{1}_{a\bmod8\in\{1,1+D\}}
\end{array} \tag{6}
```

表中为 $`R_D(2^e,a)`$。奇 $`D`$ 要求 $`v`$ 偶，$`e\ge3`$ 时 $`v=0,2\bmod4`$ 分别给 $`a=1,5\bmod8`$，每种 $`2^{e-2}`$ 个 $`v`$，每个配四个奇 $`b`$。偶平方自由 $`D`$ 时 $`v`$ 的两种奇偶分别给 $`1,1+D\bmod8`$，各有 $`2^{e-1}`$ 个 $`v`$，还要在 (3) 除以 2。前两层直接枚举奇 $`b`$。一般对角型由 (5) 和 (3) 已完全给出。等价地，若 $`c_1`$ 奇，逐 $`v`$ 数 $`b^2=(a-c_2v^2)/c_1`$ 的奇根。若 $`c_1`$ 偶，逐奇 $`b`$ 数 $`v^2=(a-c_1b^2)/c_2`$ 的奇根。只须知道右侧模 $`2^{\min(3,e)}`$。

写 $`D=t^2D_0`$，$`D_0`$ 平方自由，$`\omega=\sqrt{-D}`$ 取正虚部，$`K_0=\mathbb Q(\omega)`$，$`\mathcal O=\mathbb Z[\omega]`$。由整数基

```math
\mathcal O=\mathbb Z+f\mathcal O_{K_0},\qquad
 f=t\begin{cases}2&D_0\equiv3\bmod4,\\1&D_0\equiv1,2\bmod4.\end{cases}
 \qquad \operatorname{disc}\mathcal O=-4D .
```

参见 [Sutherland, Lecture 17, Theorem 17.18](https://math.mit.edu/classes/18.783/2023/LectureNotes17.pdf#page=9)。平方自由 $`D\equiv3\bmod4`$ 时，若 $`\ell,m`$ 同奇偶，则 $`4\mid \ell^2+Dm^2`$。写 $`\eta=(1+\omega)/2`$，有 $`\ell+m\omega=(\ell-m)+2m\eta`$，奇范数时该元素在 $`\mathcal O_{K_0}/2\mathcal O_{K_0}`$ 中必为 1。反之属于此类即有奇范数。这里不论 2 在最大整环中分裂还是惰性。大奇素数 $`\ell`$ 下，奇范数等价于 $`m`$ 偶。奇 $`q`$ 时这一半密度在 §3 零频中计一次，偶 $`q`$ 时已由单位 $`a`$ 强制，不能再取一半。2 在非极大整环中可能是导子素数，统称 $`p\mid2D`$ 为坏素数不表示它们都在域中分歧。

### 4.2　固定代表，逐个分配有向因子

$`D=5`$ 时 $`u=1+2\sqrt{-5}`$ 有 $`Nu=21`$，方程 $`x^2+5y^2=3,7`$ 均无整数解。直接要求两个元素范数为 $`3,7`$ 会漏掉这一个原始表示。以下使用 $`\mathrm{Pic}(\mathcal O)`$，即可逆分式理想模主理想的环类群，其阶记为 $`h(-4D)`$。

对任意可逆整理想 $`I`$，$`A_I=[\mathcal O:I]`$，有

```math
I\bar I=A_I\mathcal O,\qquad Q_I(x)=N(x_1e_1+x_2e_2)/A_I,\quad
 M_I=(\Re(e_i\bar e_j)/A_I)_{i,j}.
```

第一式可逐有理素数验证。可逆模在半局部环 $`\mathcal O\otimes\mathbb Z_p`$ 上自由秩一（逐极大理想选生成元再用 CRT 和 Nakayama），写 $`I_p=\lambda_p\mathcal O_p`$。乘法行列式 $`N\lambda_p`$ 的 $`p`$ 赋值正是 $`v_p(A_I)`$。同一论证给可逆理想范数的乘法性。于是 $`M_I`$ 各项均为整数，$`Q_I`$ 在每个 $`p`$ 上取到单位值，故本原。选正定向基，复平面中基的面积为 $`A_I\sqrt D`$，所以 $`\det M_I=D`$，判别式为 $`-4D`$。这里正定向指 $`\Im(\bar e_1e_2)>0`$。

可取约化基使 $`M_I=\left(\begin{smallmatrix}a&b\\b&c\end{smallmatrix}\right)`$ 满足 $`\lvert2b\rvert\le a\le c`$。取最短向量补成基，再沿它平移第二向量即得。于是

```math
1\le a\le 2\sqrt{D/3},\quad c=(D+b^2)/a\ll D,\quad
 Q_I(x)\asymp a x_1^2+c x_2^2 .
 \tag{7}
```

相同定向约化矩阵只给一个理想类，因为两套归一化基相差旋转，原格间的复相似比是两个非零域元素之商。$`a`$ 有界且 $`b^2=-D\bmod a`$，所以类数有限。平方自由时每个 $`a`$ 的根数 $`\le4\tau(a)`$，由 (5)（奇 $`p\mid D`$ 无 $`p^2`$ 层根），故 $`h(-4D)\ll\sqrt D\log(2D)`$。

给定类 $`\mathcal C`$，先取可逆整 $`I\in\mathcal C`$，在其约化基中由 CRT 选 $`x\bmod P`$，使 $`Q_I(x)`$ 与 $`P`$ 互素。取坐标大小 $`\le P`$ 的非零代表，令 $`\lambda=\sum x_i e_i`$。则

```math
\mathfrak a=\mathfrak a_{\mathcal C}=(\lambda)I^{-1}\in\mathcal C^{-1},
 \quad A_{\mathcal C}=N\mathfrak a=Q_I(x)\ll DP^2,\quad (A_{\mathcal C},2D)=1.
```

它是整理想。每类只选一次。以下用 $`A_0=A_{\mathcal C}`$，两套格均用各自固定的正定向约化基。没有任何随 $`q`$ 换代表的步骤。

#### 逐个有序因子对的双射

令

```math
\mathfrak j=(c_1,\omega)=c_1\mathbb Z+\omega\mathbb Z,\quad
 u=c_1\ell+m\omega,\quad \mathfrak u=(u)\mathfrak j^{-1}.
```

有 $`\bar{\mathfrak j}=\mathfrak j,\ N\mathfrak j=c_1,\ \mathfrak j^2=c_1\mathcal O`$。最后一式来自 $`c_1^2,c_1\omega,-c_1c_2`$ 及 $`(c_1,c_2)=1`$，因而 $`\mathfrak j`$ 即使碰到导子也可逆。$`\mathfrak u`$ 是整可逆理想，范数 $`n=F(\ell,m)`$。主型时 $`\mathfrak j=\mathcal O`$。

设 $`(\ell,m)=1,\ (n,P)=1,\ bd=n`$，$`b,d>0`$。每个 $`p\mid n`$ 均不整除 $`2D`$，也不整除 $`f`$。在这些素数上 $`\mathcal O_p=\mathcal O_{K_0,p}`$。延拓与收缩在素于导子的整理想之间互逆，因为其余局部理想均为单位理想。若惰性素理想出现，或同一分裂素数的两支都出现，则 $`\mathfrak u\subset p\mathcal O`$，即 $`u\in p\mathfrak j`$，与原始性矛盾。故在 $`p^j\parallel n`$ 处恰有一支 $`\mathfrak p^j`$。给 $`\mathfrak b`$ 分配 $`\mathfrak p^{v_p(b)}`$，余下给 $`\mathfrak d`$，得到唯一的

```math
\mathfrak u=\mathfrak b\mathfrak d,\quad N\mathfrak b=b,\quad N\mathfrak d=d .
```

特别地 $`b,d`$ 自动素于 $`2D`$，不要求 $`(b,d)=1`$。

取 $`\mathcal C=[\mathfrak b]`$。令

```math
(z)=\mathfrak a\mathfrak b,\quad \bar w=A_0u/z .
```

消去可逆理想得 $`(\bar w)=\bar{\mathfrak a}\mathfrak j\mathfrak d`$。于是 $`z\in\mathfrak a,\ w\in\mathfrak a\mathfrak j`$，且

```math
\boxed{\quad Q_1(z)=Nz/A_0=b,\quad Q_2(w)=Nw/(A_0 c_1)=d,\quad
 z\bar w/A_0=c_1\ell+m\omega.\quad} \tag{8}
```

反过来，从 (8) 取 $`(z)\mathfrak a^{-1},\ (\bar w)(\bar{\mathfrak a}\mathfrak j)^{-1}`$ 正好恢复上述两个理想。若 $`w`$ 在其基中可被整数 $`r>1`$ 整除，因 $`\mathfrak a\,\overline{\mathfrak a\mathfrak j}=A_0\mathfrak j`$，必有 $`u\in r\mathfrak j`$，矛盾。$`z`$ 也原始。给定 $`z`$ 后 $`w`$ 唯一。生成元的选择是自由的单位作用 $`(z,w)\mapsto(\varepsilon z,\varepsilon w)`$，其阶为

```math
w(\mathcal O)=\#\{(x,y)\in\mathbb Z^2:x^2+Dy^2=1\}
 =\begin{cases}4&D=1,\\2&D\ge2.\end{cases}
```

特别 $`D=3`$ 的另外四个最大整环单位不属于此整环。故每个固定 $`u,b,d`$ 恰有这个重数。

**实部限定的修正。** 定义

```math
B(z,w)=\frac{\Re(z\bar w)}{A_0 c_1}=z^t C w,\qquad
 m(z,w)=\frac{\Im(z\bar w)}{A_0\sqrt D}.
```

两者均为整双线性型，因为 $`z\bar w\in A_0\mathfrak j`$。主型 $`Q_1=Q_2=Q_{\mathcal C},\ C=M_{\mathfrak a},\ B=B_{\mathcal C}`$。这些整数多项式先在 $`\mathbb Z`$ 中算好，即使 $`(A_0,q)>1`$ 模 $`q`$ 求值也不需要求逆。恒有

```math
Q_1(z)Q_2(w)=c_1 B(z,w)^2+c_2 m(z,w)^2 .
```

只指定 $`B=\ell,Q_1=b,Q_2=d`$ 时，若 $`m\ne0`$，合计所有类得到 $`2w(\mathcal O)`$ 对，来自 $`m,-m`$ 各 $`w(\mathcal O)`$ 对。两个类互逆，可能相同。故若把上述重数理解成只用这三个标量条件，即使在同一类内也可能错误。固定 $`u`$ 须有 (8) 的有向条件。原和已含两种符号，代入双线性和时仍只除以 $`w(\mathcal O)`$。

#### 方向与内容

在上述坐标中令 $`M_i`$ 为 $`Q_i`$ 的矩阵，$`H`$ 为 $`\mathfrak a\mathfrak j\hookrightarrow\mathfrak a`$ 的整数坐标矩阵，$`\det H=c_1`$。令 $`J_0=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$。直接相乘，

```math
C=M_1 H/c_1,\quad H^t C=M_2,\quad \det C=c_2,\qquad
 T=J_0 C,\quad Q_1(Tw)=D w^t C^t M_1^{-1} Cw=c_2 Q_2(w).
 \tag{9}
```

主型中 $`J_0M_1`$ 正是乘 $`\omega`$ 的坐标矩阵，因为对基矩阵 $`E`$ 有 $`E J_0 E^t=(\det E)J_0`$ 且 $`\det E=A_0\sqrt D`$。若 $`w`$ 原始，$`g_w=\gcd((Tw)_1,(Tw)_2)>0`$ 整除 $`c_2`$，这是伴随矩阵恒等式。又 $`g_w\mid (Hw)^t Cw=Q_2(w)`$。于是

```math
v=w^\perp=Tw/g_w,\quad Q_1(v)=(c_2/g_w^2)Q_2(w),\quad
 B(z+kqv,w)=B(z,w),\quad Q_1(z+kqv)\equiv Q_1(z)\pmod q.
```

内容由 $`w\bmod c_2`$ 决定。若离开互素支撑，分 $`g\mid c_2`$ 后，已知 $`Q_2(w)=s\bmod q`$ 应先写 $`g^2Q_1(v)=c_2s\bmod q`$，只可约到模 $`q/(g^2,q)`$。主型平方自由时还可由 $`g\mid Q_2(w)`$ 先把 $`Q_2(w)`$ 按模 $`gq`$ 细分，再用 $`Q_1(v)=(D/g)(Q_2(w)/g)`$。实际支撑 $`(Q_2(w),P)=1`$ **只剩 $`g=1`$**。下文 $`v=Tw`$ 为原始向量，不同 $`w`$ 给不同 $`v`$，$`Q_1(v)=c_2s\bmod q`$ 满足 $`(c_2s,h)\mid D`$ 对一切 $`h\mid q`$ 成立。反方向若要提升，始终用原 $`w`$ 上的单位值。模 $`h`$ 映射 $`T`$ 的核大小至多 $`(h,c_2)`$，由 Smith 标准形的两个不变因子的乘积为 $`c_2`$ 得到。

**手算一例。** $`D=2,3`$ 只有主类，$`D=5`$ 有两类。可按 (7) 枚举约化矩阵。$`D=2`$ 只可能 $`a=1`$。$`D=3`$ 另有 $`a=2,b=\pm1,c=2`$，但多项式不本原。$`D=5`$ 另有 $`a=2,b=\pm1,c=3`$，两符号以换基等价，且该型不能表示 1。各主类用 $`(1,\omega)`$，

```math
Q_0(x,y)=x^2+Dy^2,\quad B_0((x,y),(u,v))=xu+Dyv,\quad
 T_0(u,v)=(-Dv,u).
```

$`D=5`$ 的非主类可用范数 **3** 的 $`\mathfrak a=(3,1+\omega)`$，和 10 互素。取基 $`(1+\omega,-2+\omega)`$，行列式为 3，得

```math
M_5=\begin{pmatrix}2&1\\1&3\end{pmatrix},\quad
 Q_5(x,y)=2x^2+2xy+3y^2,\qquad
 B_5((x,y),(u,v))=2xu+xv+yu+3yv,\qquad
 T_5(u,v)=(-u-3v,2u+v).
```

两类均有 $`m=y u-x v,\ Q_i(z)Q_i(w)=B_i(z,w)^2+5m^2`$（本式限 $`D=5`$）。无需改用范数 2 的代表。特别可取 $`q=3,9,15`$ 检验 $`q`$ 与 $`A_0`$ 共享素因子时的整数恒等式。

### 4.3　Type I 的坏素数截断和根间距

先从原和删除 $`(n,P)>1`$。若 $`\Lambda(n)\ne0`$，这些 $`n`$ 只能是 $`p^j,\ p\mid P`$。对主型每个 $`n`$ 有至多 $`6\tau(n)`$ 个元素表示，因为在最大整环中范数 $`n`$ 的理想至多 $`\tau(n)`$ 个，每个至多六个生成元。一般型用 $`Nu=c_1 n`$，同理至多 $`6\tau(c_1 n)`$。故固定型坏素数本身只有 $`O_F(1)`$ 个，连其幂每模也只有对数幂加权代价。**分解后** 的任意合数若有坏因子不能如此删去，所以在所有项上保留 $`(n,P)=1`$。

保留 $`\ell>\sqrt{X/c_1}L^{-H}`$ 的素数，权 $`\lambda_\ell=\log\ell`$，其余置零。高次素数幂 $`\ell`$ 每模代价 $`\ll_F X^{3/4}L^{O(1)}`$。小坐标矩形由 (1.1) 覆盖，固定型每模 $`\ll_L XL^{-H}/q`$ 个表示。对保留部分 $`(\ell,Pq)=1`$。其中若 $`(\ell,m)>1`$，即 $`\ell\mid m`$，表示数 $`\ll_F\sqrt X L^{O(1)}`$。带除数权和分解重数时每模代价 $`\ll_{F,\epsilon} X^{1/2+\epsilon}`$。后者可直接用 (8) 的逆向理想构造，每个 $`b,d`$ 至多 $`\tau(b)\tau(d)`$ 个理想对再乘单位数。即使不原始，理想对仍确定类，且范数素于导子。

Vaughan 分解仍用 (2.1)，本节记作 (10)。第 2.1 节两条边界带的证明只需把 $`r_2(n)`$ 换成 $`6\tau(c_1 n)`$，因 $`\tau(c_1 n)\le\tau(c_1)\tau(n)`$ 可原样使用。

先看任意正整数 $`D`$。若 $`d_i\asymp T_0`$，$`\nu_i^2+D=0\bmod d_i`$，把 $`\nu_i/d_i`$ 作任意整数平移，则

```math
d_1d_2\left[\left(\frac{\nu_1}{d_1}-\frac{\nu_2}{d_2}\right)^2+
 D\left(\frac1{d_1}-\frac1{d_2}\right)^2\right]
 =d_2\frac{\nu_1^2+D}{d_1}+d_1\frac{\nu_2^2+D}{d_2}-2\nu_1\nu_2-2D
 \ \in\mathbb Z_{\ge0}. \tag{11}
```

不同标签 $`(d_i,\nu_i\bmod d_i)`$ 使右边至少为 1。把 $`[T_0,2T_0)`$ 分成 $`O(\sqrt D)`$ 个长至多 $`T_0/(4\sqrt D)`$ 的子区间，同组第二项乘 $`d_1d_2`$ 后至多 $`1/16`$，所以圆周间距 $`\gg1/T_0`$。这是所需的有限分组结论，不能省略分组假设。(11) 也处理 $`p\mid2D`$，根数由 (5) 给出。例如平方自由时奇 $`p\mid D`$ 仅首层有根 0，偶 $`D`$ 在 2 也仅首层有根，奇 $`D`$ 在 4 需 $`D\equiv3(4)`$，自 8 起需 $`D\equiv7(8)`$。

**不分组的反例。** 取 $`D=3,\ \lambda=(1+\sqrt{13})/2`$，写

```math
d+c\lambda=(4+3\lambda)^{3j},\qquad j\ge1.
```

因 $`\lambda^2=\lambda+3`$，有 $`d^2+cd-3c^2=1`$，且 $`(4+3\lambda)^3=469+360\lambda`$，故 $`d\equiv1,\ c\equiv0\bmod6`$。取 $`ad-bc=1`$。对 $`i=0,1`$，令

```math
D_i=(ci+d)^2+3c^2,\quad N_i=(ai+b)(ci+d)+3ac .
```

展开得 $`N_i^2+3=D_i((ai+b)^2+3a^2)`$，且

```math
N_1D_0-N_0D_1=d(d+c)-3c^2=1 .
```

两个模数都与 6 互素。因 $`d/c\to(\sqrt{13}-1)/2`$，
$`D_1/D_0\to(\sqrt{13}+1)/(\sqrt{13}-1)<2`$，两根间距恰为 $`1/(D_0D_1)`$。首例为 $`184318/608761,\ 325799/1076041`$。故对 $`\nu^2=-D\bmod d`$ 直接声称**整个**倍增段有 $`\gg_D1/T_0`$ 间距会失败。

实际只用 $`(d,Pq)=1`$。对 $`r_F(d)`$ 的根 $`\nu`$，$`c_2\nu`$ 是 (11) 的根，映射逐模一一对应。若 $`r`$ 与 $`d`$ 互素，用整数 $`c_2r`$ 乘新点 $`\nu\bar r/d`$ 可回到上一组旧点。因此新点同组间距 $`\gg1/(c_2 rT_0)`$。这里及以后横线在同余中表示相应模下的逆。这个证明不需要主理想，也不需要对一般轨道援引比 (11) 更强的间距断言。主型的实际根是 $`D\nu^2=-1\bmod d`$，上述分组已足够。

#### 非零频

令 $`P_q=\prod_{p\mid P,\ p\nmid q}p,\ r=qP_q,\ U=\sqrt{X/c_1},\ V=\sqrt{X/c_2}`$。对 $`d\le yz_0`$ 只留 $`(d,Pq)=1`$。模 $`r`$ 允许的 $`m=v`$ 集合为

```math
\mathcal V_\ell=\{v\bmod r:F(\ell,v)=a_q\bmod q,\ (F(\ell,v),P_q)=1\},
 \quad
 \lvert\mathcal V_\ell\rvert=\rho_{F,\ell}(q,a_q)P_q\prod_{p\mid P_q}(1-r_F(p)/p).
 \tag{12}
```

若 $`p\mid c_2`$，保留的 $`\ell`$ 自动使 $`F`$ 在该处可逆，这些 $`p`$ 在 (12) 的 $`P_q`$ 及 $`r`$ 中可以直接删去，下文计增长 $`D`$ 时采用此约定。特别主型 $`r/q\le2`$。其余条件是 $`m=\nu\ell\bmod d`$，$`\nu`$ 走 $`r_F(d)`$ 的根。对 $`\ell\nmid d`$ 恰好等价。对 $`\ell\mid d`$ 真实和替代条件都强制 $`\ell\mid m`$，每个替代解也有 $`d\mid n`$。所差重数至多 $`1+r_F(d)\ll\tau(d)`$，由 本节的截断估计 可在 Poisson 前统一替代。

写 $`g_\ell(t)=g(F(\ell,t)/X)`$，允许附乘光滑的 $`\log(F(\ell,t)/X)`$。Fourier 变换用负号。模 $`dr`$ 作 Poisson，非零频（另乘 (10) 的除数系数）为

```math
\frac1{dr}\sum_{\nu}\sum_{k\ne0}\sum_\ell\lambda_\ell
 \widehat g_\ell(k/(dr))\, e(k\ell\nu\bar r/d)
 \sum_{v\in\mathcal V_\ell}e(kv\bar d/r). \tag{13}
```

按第 2.3 节在尺度 $`V`$ 上分部积分。对 $`d\asymp T_0`$ 只留 $`1\le\lvert k\rvert\le K_0=X^\epsilon T_0r/V`$。Mellin 分离的包络仍为 $`O_L((1+\lvert t\rvert)^{-2})`$。

分开正负 $`k`$。固定 $`d_0=d\bmod r`$ 后，按 $`n'=\lvert k\rvert\ell`$ 收集余下的系数 $`a_{n',d_0}`$，整个 $`v`$ 和放入同一系数。除去公共可积包络，有

```math
\sum_{n'\ll K_0U}\lvert a_{n',d_0}\rvert^2
 \ll X^{O(\epsilon)} K_0 P_q^2
       \sum_{\ell\ll U}\rho_{F,\ell}(q,a_q)^2
 \ll_{F,\epsilon} X^{O(\epsilon)} K_0 U. \tag{14}
```

第一步用每个 $`n'`$ 至多 $`\tau(n')`$ 个分解，第二步用 $`U\gg q`$ 及 (5.3)。主型增长 $`D`$ 时由 (1.2) 在末式多乘 $`(D,q)`$。

对全部 $`(d,\nu)`$ 一次 CS，数目 $`\ll_L T_0`$。第二因子按 $`d_0`$ 分区，在每区以 (11) 作加法大筛（间距 $`\delta_0`$ 的平方和常数 $`\ll N+\delta_0^{-1}`$）。因而对固定型，(13) 整块至多

```math
\ll_{F,\epsilon} X^{O(\epsilon)}
 \frac{V}{T_0 r}\sqrt{T_0}
 \left[r\,(r T_0+K_0U)K_0U\right]^{1/2}
 \ll_{F,\epsilon} X^{O(\epsilon)}\sqrt{q T_0 X}. \tag{15}
```

没有再按 $`v`$ 或 $`\ell\bmod q`$ 取一次三角不等式。求和 $`q\le X^\theta,\ T_0\ll X^{\alpha+\beta}`$，所得上界 $`X^{(1+3\theta+\alpha+\beta)/2+O(\epsilon)}`$。所以 非零频 的约束仍是

```math
3\theta+\alpha+\beta<1. \tag{I}
```

#### 零频的 Perron 计算

用 $`\mathcal H_{F,q}`$ 表示单变量 Dirichlet 级数，以区别于主项 $`H_F(q,a)`$。设 $`M=Pq`$。零频由 (12) 提出

```math
q^{-1}\rho_{F,\ell}(q,a_q)\ \kappa_q,\qquad
 \kappa_q=\prod_{p\mid P,\ p\nmid q}(1-r_F(p)/p).
```

保留 $`v=F(\ell,t)\asymp X`$ 为连续变量，剩下的除数系数为

```math
\sum_{\substack{b\le y\\ (b,M)=1}}\frac{\mu(b)}b
 \left[r_F(b)\log(v/b)-
 \sum_{\substack{c\le z_0\\ (c,M)=1}}\frac{\Lambda(c)}{c}r_F(bc)\right].
 \tag{16}
```

设

```math
\mathcal H_{F,q}(s)=\sum_{(b,M)=1}\mu(b)r_F(b)b^{-s}
  =\prod_{p\nmid M}(1-r_F(p)p^{-s}).
```

在 $`p\nmid M`$ 比较 $`(1-p^{-s})(1-\chi(p)p^{-s})`$，相差二次项。于是 $`\mathcal H`$ 是 $`(\zeta L(s,\chi))^{-1}`$ 乘一个在 $`\Re s>1/2`$ 绝对收敛的修正积和有限删因子。这里 $`\zeta L(s,\chi)`$ 表示 $`\zeta(s)L(s,\chi)`$。对 $`c=p^j,\ p\nmid M`$，将该处局部多项式直接换成
$`r_F(p^j)-r_F(p^{j+1})p^{-s}`$。这是 $`\sum_{(b,M)=1}\mu(b)r_F(bc)b^{-s}`$，保留了 $`p\mid b`$ 的情形。好素数根数 $`\le2`$，该处先从乘积删除再插入多项式，可避免除以可能为零的因子。全部这些级数在 $`s=1`$ 都为零。

第 2.4 节的三圆证明只把解析导子扩大 $`O(D)`$ 倍，删因子费用至多 $`\prod_{p\mid Pq}(1-p^{-3/4})^{-2}\ll_\epsilon(Dq)^\epsilon`$。故在 $`\sigma\ge3/4`$ 有界 $`\ll_\epsilon(Dq(3+\lvert t\rvert))^\epsilon`$。未除 $`b`$ 的系数仍至多 $`2\tau(b)`$，同一半整数 Perron 移线和部分求和给 (16) 等于

```math
\mathcal H_{F,q}'(1)+O_\epsilon(y^{-1/4}(DqX)^{O(\epsilon)}) .
```

内层对 $`c`$ 的绝对权和至多对数平方。$`\log v`$ 所乘的级数值为零，$`-\log b`$ 给正号导数。把 $`\zeta`$ 的简单极点提出来，

```math
\kappa_q\mathcal H_{F,q}'(1)
  =\kappa_q \prod_p(1-1/p)^{-1}\prod_{p\nmid Pq}(1-r_F(p)/p)
  =\frac q{\varphi(q)}\Psi_F(q). \tag{17}
```

中式按同一素数截点取极限。若以未删 $`P`$ 的 $`\prod_{p\nmid q}(1-r_F(p)p^{-s})`$ 定义 $`H_{D,q}(s)`$，其导数恰等于 (17) 左侧。由 (1.1)，零频绝对体积 $`q^{-1}\sum_{\ell\ll U}\rho_{F,\ell} V\ll_{F,L}X/q`$，故 Perron 误差总和有幂节省。

#### 坐标素数和

置 $`G(t)=\int_{\mathbb R}g(F(t,v)/X)\,dv`$。其上界和在正半轴的总变差均为 $`O_L(V)`$。在截断的素数区间上作乘法 Fourier 展开，

```math
T_\xi=\sum_{b\bmod q}^{*}\rho_{F,b}(q,a_q)\bar\xi(b),\qquad
 \sum_{\xi\bmod q}\lvert T_\xi\rvert\le\varphi(q)
 \left(\sum_b^{*}\rho_{F,b}(q,a_q)^2\right)^{1/2}.
```

这是有限群 Parseval 和 CS。由 Dirichlet GRH 的显式公式，
$`\sum_{p\le t}(\log p)\xi(p)=\mathbf{1}_{\xi=\xi_0}t+O(\sqrt t\log^2(2qt))`$，包括诱导特征，删去的素数及高次幂均在误差内。部分求和后每个特征误差 $`\ll_L V\sqrt U`$。乘回 (17) 及特征展开的两个分母，得到

```math
\frac{\Psi_F(q)}{\varphi(q)}
       \sum_\ell \lambda_\ell\rho_{F,\ell}(q,a_q)G(\ell)
 =H_F(q,a_q)\int_{U L^{-H}}^\infty G(t)\,dt
  + O_{F,\epsilon}\!\left(X^{3/4}q^{-1/2+\epsilon}L^{O(1)}\right).
 \tag{18}
```

$`\Psi_F(q)\ll_{F,L}1`$ 由 (1) 即得。误差求和为 $`X^{3/4+\theta/2+O(\epsilon)}`$，故 **Piece 1 单独允许 $`\theta<1/2`$**。未对每个诱导特征声称平方根圆锥和。补上小坐标积分代价 $`\ll_L XL^{-H}/q`$，因为 $`H_F(q,a)\ll_{F,L}1/q`$。最后代换 $`(t,v)\mapsto(\sqrt{c_1}t,\sqrt{c_2}v)`$，正半平面的极坐标给

```math
\int_0^\infty G(t)\,dt=\frac{\pi}{2\sqrt D}\int_0^\infty g(s/X)\,ds .
```

这同时确定了几何常数与符号重数。

### 4.4　理想格上的小分母估计

设 $`X^\kappa\le A\le X`$，$`I\subset[cA^2,CA^2]`$ 为任意区间，$`Q_1=Q_{\mathfrak a}`$ 用第 4.2 节的基。取

```math
\alpha_I(z)=\mu(Q_1(z))\mathbf{1}_{Q_1(z)\in I}
 \mathbf{1}_{(Q_1(z),P)=1},\quad
 \mathcal F(t)=\sum_{z\in\mathbb Z^2}\alpha_I(z)e(z^t t).
```

这里和下文 $`\alpha_I`$ 与截断指数 $`\alpha`$ 分开记。最后一个互素限制也可去掉。对每个固定 $`E,J>0`$，

```math
\sup_{1\le u_0\le L^E,\ p\in\mathbb Z^2,\ \lvert\xi\rvert\le L^E}
 \lvert\mathcal F(p/u_0+\xi/A)\rvert\ll_{F,\kappa,E,J} A^2 L^{-J}. \tag{1.3}
```

此结论对 $`D\le L^{E_0}`$ 也一致，常数另依固定 $`E_0`$。相应圆盘并集的面积 $`\ll L^{5E}/A^2`$，故其上 $`\lvert\mathcal F\rvert^2`$ 积分为 $`O_J(A^2L^{-J})`$，用点态引理时预增 $`J`$。

**从整环格到射线类。** 本段将坐标 $`z`$ 与其复元素互相识别。设 $`\mathcal B=\mathfrak a\mathcal O_{K_0}`$，$`N\mathcal B=A_0`$，且 $`f\mathcal B\subset\mathfrak a\subset\mathcal B`$。设 $`r=fu_0`$，则 $`r\mathcal B\subset u_0\mathfrak a`$。所以成员资格和有理相位均由 $`z\bmod r\mathcal B`$ 决定。特别 $`f=2`$ 用的是最大整环内模 $`2u_0`$ 的细分。在 2 处 $`\mathfrak a`$ 局部等于 $`\mathcal O`$，在 $`f=2`$ 的奇范数支撑上正是第 4.1 节的剩余类 1。

对非零权令 $`\mathfrak l=(z)\mathcal B^{-1}`$，则 $`N\mathfrak l=Q_1(z)`$ 平方自由。分解
$`\mathfrak l=\mathfrak l_0\mathfrak l_1`$，前者只取 $`r`$ 上方的部分，后者素于 $`r`$。所以 $`N\mathfrak l_0\mid\operatorname{rad}(r)`$，至多 $`3^{\omega_0(r)}`$ 种选择，惰性支不能出现。互素限制若有冲突即舍去。置 $`\mathcal B_0=\mathcal B\mathfrak l_0`$，细分 $`z\bmod r\mathcal B_0`$，每个 $`\mathfrak l_0`$ 至多 $`r^2`$ 类。只留在每个 $`\mathfrak p\mid r`$ 局部生成 $`\mathcal B_0`$ 的类。这样即使 $`\mathfrak l_0`$ 非主，也没有除以其生成元。

每个非空类选非零代表 $`z_*`$，$`\mathfrak l_*=(z_*)\mathcal B_0^{-1}`$。此类中的 $`z`$ 与

```math
\mathfrak l_1\ \text{整且素于 }r,\qquad
 \mathfrak l_1\mathfrak l_*^{-1}=(\lambda),\qquad
 \lambda\equiv1\bmod r\mathcal O_{K_0},\quad z=\lambda z_*
```

对应。同余按 $`r`$ 上方素理想局部解释。确实在这些地方 $`z_*`$ 生成 $`\mathcal B_0`$，其余地方由 $`\mathfrak l_1`$ 的整性保证 $`z\in\mathcal B_0`$。每个理想的生成元自由度是 $`U_r=\{\varepsilon\in\mathcal O_{K_0}^\times:\varepsilon\equiv1\bmod r\}`$。

角模 $`m_0`$ 上若 $`\varepsilon^{m_0}\ne1`$ 对某 $`\varepsilon\in U_r`$ 成立，求和为零。否则
$`(\lambda)\mapsto(\lambda/\lvert\lambda\rvert)^{m_0}`$ 在上述射线主理想群上良定义。它延拓到所有素于 $`r`$ 的分式理想（有限商逐个循环生成元开根），得到 Hecke 特征 $`\lambda_{m_0}`$。把 $`\mathfrak l_1`$ 的射线类条件以有限群正交性展开，除固定单位模因子与 $`\lvert U_r\rvert`$ 外，是对 $`\lambda_{m_0}\xi_0`$ 的平均，$`\xi_0`$ 遍历射线类特征。角相位取商时常数为 $`(z_*/\lvert z_*\rvert)^{m_0}/\lambda_{m_0}(\mathfrak l_*)`$。这一步允许相容的全部角指标。计数的 $`w(\mathcal O)`$ 与此处的 $`U_r`$ 作用对象不同。

**解析估计。** 写 $`\lambda'=\lambda_{m_0}\xi_0`$，有限导子 $`\mathfrak f'\mid(r)`$。提出 $`\mu(N\mathfrak l_0)`$，对 $`\mathfrak l_1`$ 关联系数为 $`\mu(N\mathfrak l_1)\lambda'(\mathfrak l_1)`$，余下互素条件只删 $`rP`$ 上的适当因子。其级数为

```math
L(s,\lambda')^{-1}\mathcal E(s).
```

分裂处所要的是 $`1-(\lambda'(\mathfrak p)+\lambda'(\bar{\mathfrak p}))p^{-s}`$，惰性处为 1，分歧处为通常一次因子。与倒 $`L`$ 比较，未删处均仅差 $`O(p^{-2\sigma})`$ 的相对修正（$`\sigma\ge3/4`$），删处付 $`\prod_{p\mid rP}(1-p^{-\sigma})^{-2}`$。这给 $`\mathcal E`$ 的绝对上界。

有限阶按第 1.3 节对射线类域应用 Dedekind ERH。非零角型取 $`\mathcal C=10\lvert\operatorname{disc}K_0\rvert\,r^2(3+\lvert m_0\rvert+\lvert t\rvert)^2`$。域次数恒为二，平方特征导子仍整除 $`(r)`$，故第 1.3 节三项正性证明逐项适用。

最后把 $`I`$ 的端点在 $`A^2L^{-H_1}`$ 内光滑化。约化基 (7) 给边界代价 $`O(A^2L^{-H_1}+A+1)`$，由椭圆面积及周长界即得。把剩余因子 $`e(z^t\xi/A)`$ 与光滑权写成 $`(\log(\lvert z\rvert^2/(A_0 A^2)),\arg z)`$ 的函数。(7) 保证从归一化复平面回到坐标的逆矩阵范数有绝对上界。任意 $`k`$ 阶导数 $`\ll_k L^{k(H_1+E+O(1))}`$。作 Mellin–角 Fourier 反演，尺度因子为 $`(A^2/N\mathfrak l_0)^s`$。初线 $`1+1/L`$ 上绝对级数 $`\le\zeta(1+1/L)^2`$，分部积分可截到 $`\lvert m_0\rvert,\lvert\Im s\rvert\le L^{H_2}`$，先定 $`H_1`$ 再取充分大的 $`H_2`$。

此时 $`D\le L^{E_0}`$ 给 $`\log\mathcal C\ll\log L`$，在半宽无零区内倒 $`L`$ 至多 $`L^{O(1)}`$。例如取以 $`1+c_0/(4\log L)+it`$ 为心、半径 $`c_0/\log L`$ 的无零圆，对解析对数用凸性、中心 Euler 积及 Borel–Carathéodory 到四分之三半径，主极点先如第 4.3 节消去。故可移到 $`1-c_1'/\log L`$，水平边由再提高分部积分阶数控制。新线的 $`\exp(-c_2'\log X/\log L)`$ 吸收全部固定对数损失，包括剩余类数与角模数。由此得 (1.3)。

### 4.5　两套格上的直线证明如何衔接

在 (10) 的第三项中按第 4.3 节取一个矩形，$`b\asymp A^2,\ d\asymp B^2,\ AB\asymp\sqrt X,\ A^2\gg X^\alpha,\ B^2\gg X^\beta`$。用 (8) 后每类每矩形需估计

```math
C_q=\sum_{\substack{w\ {\mathrm{primitive}}\\Q_2(w)\in I_d,\ (Q_2(w),P)=1}}
 \beta_0(Q_2(w))\sum_z \alpha_I(z)\lambda_{B(z,w)}
 \mathbf{1}_{Q_1(z)Q_2(w)=a_q\bmod q}. \tag{19}
```

全式再乘 $`1/w(\mathcal O)`$ 求和。非原始目标的加回费用见第 4.3 节。特别不能因 $`q`$ 变化而在 $`\alpha_I`$ 中插入与 $`q`$ 互素的限制。非单位 $`Q_2(w)\bmod q`$ 的项直接按零处理。

为跟踪系数依赖，定义

```math
Y=\sqrt{c_2}\,B,\quad v=Tw,\quad \lvert v\rvert\ll Y,\quad
 K=\frac{A}{RY}.
```

由 (7)、(9) 得上述欧氏上界和 $`Q_1(v)\asymp Y^2`$。支持中 $`\lvert z\rvert\ll A,\ \lvert w\rvert\ll B`$。先按 $`\gamma=z\bmod q`$ 与 $`\ell=B(z,w)`$ 分组，保留

```math
Q_1(\gamma)=a_q/Q_2(w)\bmod q,\qquad \ell=B(\gamma,w)\bmod q.
```

在 $`(q,w,\gamma,\ell)`$ 上作 CS。由 (1.1)，每个 $`w`$ 有 $`\ll_L q`$ 个 $`\gamma`$，每个 $`\gamma`$ 至多 $`O(AB/q+1)`$ 个 $`\ell`$，从而

```math
\left(\sum_{q\sim R}\lvert C_q\rvert\right)^2\ll_L RAB^3\,\mathcal D,\qquad
 \mathcal D=\sum_{q,w,\gamma}^{\mathrm{adm}}\sum_{\ell\in\mathbb Z}
 \left\lvert\sum_{\substack{z=\gamma(q)\\B(z,w)=\ell}}\alpha_I(z)\right\rvert^2.
 \tag{20}
```

$`B`$ 无自变量时表示尺度。用 $`\tau(q)^2`$ 的平均，上式第一因子也可对增长 $`D`$ 一致。行内两点之差为 $`kqv`$，因为 $`v`$ 是整核的原始生成元。用 $`Q_1^{1/2}`$ 的三角不等式得 $`\lvert k\rvert\ll K`$。这一判断不需要 $`\lvert v\rvert\gg Y`$。

在 $`K`$ 为正幂的范围内取非负光滑紧支撑函数在 $`k/K`$ 的采样，归一化成 $`\sum p_k=1`$。定义

```math
M_{qw}(z)=\mathbf{1}_{Q_1(z)Q_2(w)=a_q(q)},\quad
 P_{qw}f(z)=\sum_k p_k f(z+kqv),\quad T_{qw}=M_{qw}P_{qw}^*P_{qw}M_{qw},
```

```math
V(f)=\sum_{q,w}\langle f,T_{qw}f\rangle,\qquad
 W(t)=\left\lvert\sum_k p_k e(kt)\right\rvert^2\ll_j(1+K\lVert t\rVert)^{-j}.
```

衰减由离散分部求和。$`M_{qw}`$ 与移位交换。一条线上的有限序列同平滑序列的总和相等，后者支撑长 $`O(K)`$。由 CS 得

```math
\mathcal D\ll K V(\alpha_I),\qquad
 V(\alpha_I)\ll_j A^2Y^2 L^{-j}
 \ \Longrightarrow\
 \sum_{q\sim R}\lvert C_q\rvert\ll_L A^2B^2 c_2^{1/4} L^{-j/2}. \tag{21}
```

这是对线总和的控制，不逐项放大带符号的相关。谱分解之前可丢弃 $`\tau(q)>L^{C_0}`$ 或 $`\tau(Q_2(w))>L^{C_0}`$ 的项。确实 $`\lVert P\rVert\le1`$，每项 $`V`$ 至多 $`O(A^2\tau(q)^2/q)`$，因 $`A\ge q`$ 且 (1.1)。对素于 $`P`$ 的 $`d`$，$`Q_2(w)=d`$ 的表示数 $`\le w(\mathcal O)\tau(d)`$，用 $`(w)(\mathfrak a\mathfrak j)^{-1}`$ 即得。除数矩和足够大的 $`C_0`$ 给任意对数节省。剩下方向满足

```math
\#\{w:Q_2(w)=s\bmod h\}\ll_L 1+B^2/h\le 1+Y^2/h . \tag{22}
```

此处按实际整数值计数，未假设 $`B\ge h`$。

在 (4.4) 中把 $`W(\tau\cdot w)`$ 改成 $`W(\tau\cdot v)`$，把内层圆锥改成 $`Q_1(\gamma)=a_q/Q_2(w)`$。类 Fourier 变换只用了加法群，所有 Jacobian 保持不变。组内正交后固定方向用 (1.1)，固定 $`\delta\bmod h`$ 用 (22)。于是

```math
b_0\ll_L \min\{m_0,1+Y^2/q,hm_0/q,(Y^2+h)/q\}.
```

第一、二项适用于全体原像，第三、四项按 $`h`$ 组使用，分组的 CS 已计入。这里只对模数平均的非负能量作上界，系数 $`\alpha_I`$ 在不同模数上逐字相同。

固定 $`\theta<1/8`$。固定型选

```math
\alpha>1/2+\theta,\quad \beta>0,\quad 3\theta+\alpha+\beta<1.
 \tag{26}
```

可取 $`\eta>0`$ 足够小，使

```math
Y\gg X^{10\eta},\quad K\gg X^{10\eta},\quad A\gg R^2X^{10\eta},
 \quad AY\gg R^4 X^{20\eta}. \tag{27}
```

因为 $`K\asymp A^2/(R\sqrt{c_2 X})`$，$`1/4+\theta/2>2\theta`$。三个方向段只用 (27)。当 $`Y\le RX^\eta`$，还得 $`A\gg R^3X^{19\eta}`$。下文 $`Z=L^{C_1}`$，使 $`W`$ 在 $`\lVert\tau^t v\rVert> Z/K`$ 的尾有足够节省。在 $`Y^2<q`$ 的段先另取幂宽带。先固定所求节省和第 4.5 节的除数截断，再固定尾界与方向数门槛，最后选大分母截点和 (1.3) 的节省。每个对数门槛只须压过此前已固定的损失。

长段 $`Y\ge RX^\eta`$ 的共振条件为 $`\lVert\tau^t v\rVert\le Z/K`$。固定单位 $`s=Q_2(w)\bmod q`$，若每个 $`s`$ 都只有至多 $`Y^2/(qL^{C_2})`$ 个共振方向，固定 $`\gamma`$ 用这个上界已够。否则按下式处理，先设 $`(D,q)\le L^{C_b}`$。

由 (1.1) 至多有 $`O_L(q)`$ 个 $`v\bmod q`$。稠密类 $`v=v_0+qj`$ 中，$`j`$ 的盒边长为 $`Y/q`$。第 3.3 节 Fejér 及逐行计数给既约中心 $`\xi/v_*`$，其中 $`v_*\mid dq,\ d\ll_L1,\ \lvert\tau-\xi/v_*\rvert\ll_L1/(KY)`$。记此式为 (28)。

**用原来全部共振方向降低分母。** 令 $`h=(v_*,q)`$，则 $`v_*/h\mid d`$。由 (28)、$`\lvert v\rvert\ll Y`$，原门槛中的每个方向满足
$`\lVert\xi^tv/h\rVert\ll_L1/K`$。可取的投影值至多 $`O_L(1+h/K)`$ 个。它们满足 $`Q_1(v)=c_2s\bmod h`$，且 $`(c_2s,h)\mid D`$。用 (5.3) 作 CS，模 $`h`$ 的 $`v`$ 数

```math
\ll_{\epsilon,L}\sqrt{(1+h/K)h^{1+\epsilon}},
```

已吸收 $`(D,h)^3`$。对每个这样的 $`v\bmod h`$，由 (9) 至多 $`(c_2,h)`$ 个 $`w\bmod h`$，再用 **单位值** $`Q_2(w)=s\bmod q`$ 提升，每个至多 $`\ll_L q/h`$ 个 $`w\bmod q`$。每个得到的 $`v\bmod q`$ 在盒中至多 $`O((Y/q)^2)`$ 个向量，$`T`$ 在整数格上单射。因此

```math
\frac{Y^2}{qL^{C_2}}
 \ll_{\epsilon,L}(Y/q)^2(q/h)\sqrt{(1+h/K)h^{1+\epsilon}}.
```

相除后右边的相对界为
$`O_{\epsilon,L}(h^{-1/2+\epsilon/2}+h^{\epsilon/2}K^{-1/2})`$。先取 $`\epsilon`$ 小到第二项有幂节省，故 $`h\le L^{O(1)}`$，进而 $`v_*\le L^{O(1)}`$。这一步没有在坏素数上把 $`T`$ 当作可逆矩阵，也没有假设非单位圆锥的提升是光滑的。

**模数重数。** 每个 $`qt=\tau`$ 的原像满足

```math
\lvert t-t_0\rvert\ll_L 1/A,\quad u=\operatorname{den}(t_0)\mid qv_*,
             \quad v_*\le L^{O(1)}. \tag{29}
```

因 $`A\gg R^2X^{10\eta}`$，固定 $`t`$ 至多有一个这样的有理中心，不同中心距离至少 $`1/(R^2L^{O(1)})`$。给定 $`u,v_*`$，可用的 $`q`$ 是 $`u/(u,v_*)`$ 的倍数，在整个块的数目至多 $`2Rv_*/u`$，无须加 1。对 $`v_*`$ 求和仍只费对数幂。由 (22)、(23)，每模每点付 $`\ll_L Y^2/q`$，先固定 $`t`$ 数模数再积 $`\lvert\mathcal F(t)\rvert^2`$，总能量 $`\ll A^2`$。$`u>L^{C_3}`$ 时由重数获得任意节省，$`u\le L^{C_3}`$ 时由 (1.3) 得同一结论。故 (21) 成立。只用本节可取 $`\beta>2\theta`$，和 (26) 合并给 $`\theta<1/12`$。

中段 $`\sqrt R X^\eta<Y\le RX^\eta`$ 和短段 $`Y\le\sqrt R X^\eta`$ 不再需要反解模 $`q`$ 的方向。具体地，中段取行 $`(v,n_v)`$ 和尺度 $`Y`$，三维行列式为 $`K/(ZY^2)`$。投影共线至多两点，满秩给 $`O(ZY^2/K)`$ 点，故超标只能是平面图。最大行列式 $`\Delta_*\gg m_0d`$，从而

```math
d\ll_L q,\qquad \left\lvert t-t_0\right\rvert\ll_L R/(Ad),\qquad
 \rho^2 U^3\ll_L R^6/A^2=o(1).
```

第 3.4 节的模数比例及小 $`h`$ 重缩只用这三式和组系数。短段用 $`K\gg R^2X^{18\eta}, A\gg R^{7/2}X^{19\eta}`$。不同 $`w`$ 的整数像不同，故对 $`v`$ 的见证标签逐行逐列使用 (7.1)。物理空间的两掩码对同一 $`w`$ 要求两个单位值 $`Q_1(z)`$，相容时合成模 $`[q,q']`$ 的单位值。原支撑经卷积只扩至 $`O(A)`$，故 (7.2) 的右边至多 $`O_L(A^2Y^2)`$。再用 (7.5+) 把大分母组压至 $`\tau(u)(u^{-1/2}+Y^{-2})`$ 倍，小组内 $`\lvert\epsilon_\tau^t v\rvert\ll_L Z_+/K<1/2`$，最后用第 4.4 节。这就逐段给出 (21)。

### 4.6　增长的判别式和不同素数

对平方自由主型 $`D\le L^{E_0}`$，(11) 的分组数、(14) 的局部损失、(9) 的核、(5.3) 开方后的 $`(D,h)^3`$ 都是固定对数幂。具体地，(15) 中 $`r\le2q,\ U=\sqrt X,\ V=\sqrt{X/D}`$，因此 $`K_0U=X^\epsilon T_0r\sqrt D`$，且新点间距倒数至多常数倍 $`DrT_0`$。所有新增费用都由严格幂余量支付。主项中 $`\Psi_D(q)\ll_\epsilon(Dq)^\epsilon`$ 由第 4.3 节的倒函数界和绝对收敛修正得到，处理仅有对数节省的边带时，对 $`q`$ 的依赖用 $`\prod_{p\mid q}\psi_p^{-1}\ll(\log(2q))^{O(1)}`$。在 (27) 中先缩小 $`\eta`$，便可吸收 $`K`$ 分母的 $`\sqrt D`$。取 $`C_b>E_0`$，所有模数都满足长段的限制。每类 (21) 损失 $`D^{1/4}`$，类数至多 $`O(\sqrt D\log(2D))`$，相对 $`X/\sqrt D`$ 总计 $`O(D^{5/4}\log(2D))`$。第 4.4 节可给任意对数精度，故相对误差也可任意节省。若 $`D`$ 为固定正幂，非零角型的无零宽度可能只有 $`1/\log X`$ 量级，以上推理不再给出这一结论。

**消去重数。** 对 $`D\ge2`$ 和 $`p\nmid 2D`$ 的有理素数，$`\mathfrak u`$ 若存在，范数为 $`p`$，只能是分裂处两个共轭素理想之一。给定一支，$`\mathfrak j\mathfrak u`$ 的生成元只有 $`u,-u`$。条件 $`\ell>0`$ 恰留一个。另一支由共轭给出，实部相同，虚部反号。因为 $`m=0`$ 时 $`c_1\ell^2`$ 不可能为素数，恰有两个有符号表示，且素坐标条件对两者同时成立。坏素数是有限例外。对于 $`D=1`$ 回到第 3.8 节的坐标交换检验。因此在 (18) 中插入 $`1/\log\ell`$ 和 $`1/\log n`$ 后，积分必须除以二，得到 $`H_F I_F/2`$。主项增量由椭圆面积增量控制。非单位类只有单个底素数的幂，表示数上界已在截断时证明。公共网格和除数权截断的所有额外损失至多为固定对数幂，在 $`D\le(\log x)^{E_0}`$ 内预增精度即可。定理 A 得证。

## 5　从八分之一到二十二分之三

这一节回到高斯型。先把两道限制写在同一行。几何覆盖需要 $`\sqrt X>R^4`$，而整模步长需要 $`A>RB`$。改善其中一道，另一道仍会在 Vaughan 的交点截住指数。下面逐条检查六种改法。式号 (3.2) 指第 2.3 节的非零频界。为方便查算，本节的 §4、§5、§6、§7 分别指第 3 节的直线、长、中、短方向论证。

以下证明只使用前文输入及两个经典有限域界，即素数模 Kloosterman 的 $`2\sqrt p`$ 界和有限域多项式二次特征和的 Weil 界，后者只对不能写成常数乘平方的有界次多项式使用。参见 [Weil 界讲义](https://www.math.toronto.edu/swastik/courses/finitefields-F23/polycharsum.pdf) 和 [Kloosterman 和讲义](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf)。

### 路线 1　Type I 的联合大筛

**已证的计算。** 记 $`Y=\sqrt X,\ K_0\asymp X^\epsilon TR/Y,\ N\asymp K_0Y`$。去掉固定幂小损失，单模平方内有 $`R`$ 组，每组的基本大筛费用 $`(TR+N)N\asymp N^2`$。把所有 $`q`$ 同时放进第一次 CS，外层点数变为 $`RT`$，内层仍有 $`R^2`$ 组，故

```math
\frac{Y}{TR}(RT)^{1/2}(R^2N^2)^{1/2}\asymp Y\sqrt T R^{3/2}.
```

这一操作对固定 $`a`$ 完全一样。令 $`S_{q,d_0}`$ 为第 2.3 节中已剥离 Mellin 包络的多项式。如果能在实际采样点证

```math
\sum_{q\sim R}\sum_{d\sim T,(d,q)=1}\sum_{\nu^2=-1(d)}
 \lvert S_{q,d\bmod q}(x_{d,\nu})\rvert^2
 \ll X^{O(\epsilon)} R^{2-\xi}N^2, \tag{I(\xi)}
```

则 $`k=3-\xi`$。需要的是整体取样改进。对任意按 $`q,d_0`$ 独立的多项式，仅有 $`\sum_n\lvert c_n\rvert^2\le N`$ 时此改进一般不成立。只要该组有一个点 $`x_0`$，取 $`c_n=e(-nx_0)`$，能量在此点达到 $`N^2`$。在 $`T=R^5`$ 的临界尺度，有 $`\gg R^2/\log R`$ 个非空组。事实上取 $`q\sim R`$ 为奇素数，每个单位 $`d_0`$ 与 $`d=1\bmod4`$ 合成模 $`4q`$ 的单位类。Dirichlet GRH 的素数定理在 $`[T,2T)`$ 上给主量 $`\asymp T/q`$ 和误差 $`O(\sqrt T\log^2 T)`$（对数权），故存在分裂素数 $`d`$ 及其根。这否决只用这些独立范数推出 $`\mathrm{I}(\xi)`$ 的方案，未构造真实乘积系数的反例。

把圆锥相位在素数模 $`q`$ 上按坐标作 Fourier 展开，非零纵频时每系数由 (G1) 至多 $`2/\sqrt q`$。对纵频 $`c`$ 和第一坐标 $`b`$ 求纤维和模方，总量由正交为 $`q(q-\chi_4(q))`$。零纵频只占 $`O(q)`$，故有非零纵频的归一化 Fourier 二范数平方至少为常数。其一范数至少为常数倍的 $`\sqrt q`$，不能免费逐频拆开。

**精确 LP。** 若 $`\mathrm{I}(\xi)`$ 可证，保持原几何时上确界仍至多 $`1/8`$。采用下文路线 3 的几何时，对 $`2\le k\le3`$ 为

```math
\min\{1/[2(k+1)],\,1/(k+4),\,3/22\}. \tag{L1}
```

依次代入 $`k=3,5/2,2`$ 得 $`1/8,3/22,3/22`$。若连几何条件也完全移除且仍需 $`\alpha>4\theta`$，依次为 $`1/8,1/7,1/6`$。$`1/5`$ 甚至与最后这组约束的 $`k=2`$ 不相容。固定 $`a`$ 没有改变任何一项中 $`(d,q)=1`$ 的逆元或 $`d_0`$ 计数。对真实系数的 $`\mathrm{I}(\xi)`$ 在这里 **未证**。

### 路线 2　交换因子和重新分组

交换保持点积与范数，但 $`\beta_0`$ 在 $`(V,2V]`$ 上仅分裂素数的零频贡献就达 $`8\sum_{p\equiv1(4)}\log p\asymp V`$，违反 (1.3)。对 Heath–Brown 分解，令 $`Z=(2X)^{1/k}`$，展开 $`1-(1-\zeta\sum_{n\le Z}\mu(n)n^{-s})^k`$，乘负对数导数，得

```math
\Lambda=\sum_{j=1}^k(-1)^{j-1}{k\choose j}
 \mu_{\le Z}^{*j}*1^{*(j-1)}*\log\qquad(n\le2X).
```

双向直线法要求某个正幂子积的指数小于 $`1/2-\theta`$，Type I 要自由因子长于 $`X^{3\theta}`$。$`k=2`$ 的两条 Möbius 因子可均近平方根，自由因子取 1 和 2，两个条件都落空。Buchstab 保留两个近平方根的筛后因子也如此。$`k=3,4`$ 若有三个以上正幂原子，最小者至多三分之一。若仅两条且均大于三分之一，则均为自由变量，至少一个接近平方根。因此即使在假想所有长组都能中心化的模型，尺寸只到 $`1/6`$。实际取 $`j=3`$ 的三个自由因子各为三分之一幂，Möbius 因子全取 1。超过八分之一时不能用 Type I，任两条合成长边的零频却至少为 $`X^{2/3}/L^2`$ 量级，限制两因子为不同分裂素数即可。这说明需要另算主模型。

### 路线 3　独立改进 Type II 的几何范围

**引理 G。** 在 §§4–7 的共用系数条件下，保留 $`A^2\gg X^{1/2+\theta+c},\ B\gg X^c,\ R\le X^\theta`$，可把该 Type II 结论的范围放宽为

```math
\theta<3/22 . \tag{G}
```

这一引理本身尚未改善全模数 Vaughan 交点。下面依次修改三个方向段。

**障碍定位。** 写 $`\sqrt X=R^\lambda`$ 暂忽略严格余量。$`B=R`$ 时 $`A=R^{\lambda-1}`$，原 §6 满秩排除要 $`K>R`$，共线和其后的计数要 $`A>R^3`$，均给 $`\lambda>4`$。$`B=\sqrt R`$ 时 $`K=R^{\lambda-2}`$，旧短段三点行列式要 $`K>R^2`$，也给 $`\lambda>4`$。在 $`D_0=H_0\asymp R`$ 时新 $`\min(1,h/d)`$ 仍为常数。单靠 (4.5+) 无法改变这个角落。

#### G1　将长方向推到 $`B\ge R^{3/4}X^\eta`$

仅需在此新入口至原长段之间证明同样结论。以下 $`A\gg R^2X^{c_0}, K\gg X^{c_0}`$。可先删去 $`q`$ 中 2 部分和所有指数至少 2 的奇素幂之积 $`g>L^{C_g}`$ 的模数。事实上令 $`d=\prod_{p^e\parallel q}p^{\lfloor e/2\rfloor}`$，则 $`g\le2d^3`$，$`d^2\mid q`$，此类模数数目 $`\ll R L^{-C_g/3}`$（从 1 起数倍数）。由 §4 原支撑平凡界支付，$`C_g`$ 可先定。余下 $`q=gq_1,\ (q_1,g)=1,\ q_1`$ 奇且平方自由。

对 $`s`$ 单位、$`a\in(\mathbb Z/q)^2`$，令 $`d=\operatorname{den}(a/q)`$。有

```math
\left\lvert\sum_{Nv=s(q)}e(a\cdot v/q)\right\rvert\ll_{\log} q/\sqrt d. \tag{G1}
```

模 $`p\mid q_1`$ 若频率非零，以加法正交插入 $`Nv=s`$，零乘子项为零，非零乘子用两个 Gauss 和得
$`\chi_p(-1)\sum_{b\ne0} e((-bs-Na\,\overline{4b})/p)`$。
$`p\mid Na`$ 时是 Ramanujan 和，其余用 Weil 界。零频 $`p-\chi_4(p)`$。CRT 中的频率只乘局部单位。模 $`g`$ 用 (1.1)，损失 $`\sqrt g`$ 可付，$`2^{\omega(q_1)}\le\tau(q)`$ 已截断。由此得 (G1)。

取固定非负光滑紧支撑盒权 $`\Phi`$，在包含方向环带和单位方盒的固定大方盒上至少为 1。对任意 $`\xi`$ 考虑
$`\sum_{Nw=s(q)}\Phi((w-b)/Y)e(\xi\cdot w)`$，$`b\in\mathbb R^2`$。有限 Fourier 展开再 Poisson，除以 $`Y^2/q`$ 后，模至多

```math
L^{C_0}\sum_{d\mid q}d^{-1/2}
 \sum_{\substack{a\in\mathbb Z^2\\ (a_1,a_2,d)=1}}(1+Y\lvert\xi-a/d\rvert)^{-N}. \tag{G2}
```

平移只贡献模一相位。对 $`N>4`$，内和 $`\ll_N1+(d/Y)^2`$，通过按距离 $`2^j/Y`$ 的同心环点数求和。若无点在 $`L^E/Y`$ 内，可另得 $`O(L^{-E})`$ 倍，用 $`N-1>4`$ 即可。因此所有 $`d>L^D`$ 合计

```math
\ll_{\log} L^{-D/2}+q^{3/2}/Y^2.
```

在 $`Y=B/L^F`$ 且 $`F`$ 任意预先固定时，第二项有幂余量。无相位时由全和界得任意这类盒内点数 $`\ll L^{C_0'}Y^2/q`$，其中 $`C_0'`$ 可与 $`F`$ 无关，因 $`q^{3/2}L^{2F}/B^2=o(1)`$。有相位时，若和的模 $`\ge B^2/(qL^P)`$，取 $`Y=B`$，则先选 $`D`$ 再选 $`E`$ 足够大，必有分母 $`\le L^D`$ 的点与 $`\xi`$ 相距 $`\le L^E/B`$。

现在某 $`s`$ 至少有 $`B^2/(qL^C)`$ 个共振方向。在 $`\Phi(w/B)`$ 加权的整个圆锥上对 $`\tau\cdot w`$ 用 §5 的 Fejér 核，阶数取 $`M=\lceil L^{C+C_0'+3}\rceil`$，$`MZ/K=o(1)`$。峰区贡献 $`\ge M B^2/(2qL^C)`$，压倒常项。故某 $`1\le m<M`$ 的指数和 $`\gg B^2/(qL^C)`$，从 (G2) 得

```math
\tau=p/v+\epsilon,\qquad v\le L^{O(1)},\quad \lvert\epsilon\rvert\ll L^{O(1)}/B.
```

还须精化半径。若 $`\lambda=\lvert\epsilon\rvert>0`$，所有共振点满足 $`\lVert v\epsilon\cdot w\rVert\le vZ/K`$。在 $`O(B)`$ 盒内只出现 $`O(1+v\lambda B)=L^{O(1)}`$ 条带，每条宽 $`O(Z/(K\lambda))`$。用边长 $`Y=B/L^F`$ 的方盒覆盖，所需个数至多

```math
O_{\log}\!\left((B/Y)(1+Z/(K\lambda Y))\right)
```

（沿长轴分段，再横向覆盖）。前因子的对数指数不依 $`F`$。用上述无相位盒上界，相对 $`B^2/q`$ 的总数为
$`O_{\log}(L^{-F}+Z/(K\lambda B))`$。先定 $`F`$ 吸掉第一项，得 $`\lambda\ll_{\log}1/(KB)`$。$`\lambda=0`$ 自动成立。此后正是 (5.4) 的情形，按 §5 求和。至此无须在 $`B\approx R`$ 使用 §6。

#### G2　中方向的固定范数限制

现在改用 $`\theta<3/22`$。取 $`\eta>0`$ 足够小使

```math
\sqrt X\gg R^{11/3}X^{100\eta},\qquad K,B\gg X^{10\eta},
 \qquad A\gg R^2X^{10\eta}.
```

这由 $`(11/3)\theta<1/2`$ 和 (G) 的长短比假设给出。在
$`\sqrt R X^\eta<B\le R^{3/4}X^\eta`$ 内，$`A\gg R^{35/12}X^{99\eta}, K\gg R^{7/6}X^{98\eta}`$。继续沿用 G1 的删模和 $`\tau(q)`$ 截断。与 §5 一样，若每个 $`s`$ 的共振数都小于 $`B^2/(qL^C)`$ 已足。否则取超标的单位 $`s`$。对全体共振向量作 §6 的秩判断和最大行列式估计，得到 (6.1)–(6.2) 及共同的指数 $`d`$ 格 $`\mathcal L`$。这里 $`K\gg RX^{c'}`$ 已足够排除秩三。

**行计数。** 取 $`\mathcal L`$ 中最短非零向量 $`v`$。由边长 $`\lceil\sqrt d\rceil`$ 的整数正方形有多于 $`d`$ 个点，两个点在同一陪集，故 $`\lvert v\rvert\ll\sqrt d`$。过格点的平行线由 $`\det(v,w)`$ 区分。因为格子指数为 $`d`$，此行列式是 $`d`$ 的倍数。故在 $`\lvert w\rvert\ll B`$ 内至多 $`O(1+B/\sqrt d)`$ 条线。每条线的格点是 $`w_0+n v`$，因为 $`v`$ 在该格的该直线上生成最小正步长。参数区间长 $`O(B/\lvert v\rvert)`$。

仍写 $`q=gq_1`$，$`q_1`$ 奇平方自由，$`g\le L^{C_g}`$。令
$`m=q_1/(q_1,v_1,v_2)`$。对于 $`p\mid m`$，

```math
Nv\, n^2+2(w_0\cdot v)n+Nw_0-s=0\bmod p
```

绝不为恒等式。否则 $`v\ne0\bmod p`$ 是各向同性向量，$`w_0`$ 正交于 $`v`$，故为其倍数，$`s=0\bmod p`$ 矛盾。因此每素数至多两根，CRT 后每行至多

```math
2^{\omega(m)}(1+O(B/(m\lvert v\rvert)))\ll_{\log}1+B/q\ll_{\log}1.
```

用到了 $`(q_1,v_1,v_2)\le \lvert v\rvert`$ 和本段 $`B/q\ll1`$。确实 $`B\gg X^{10\eta}, B\le R^{3/4}X^\eta`$ 推出 $`R\gg X^{12\eta}`$，故 $`B/q\ll R^{-1/4}X^\eta\ll X^{-2\eta}`$。$`m=1`$ 亦适用。超标的 $`s`$ 于是满足

```math
\frac{B^2}{q L^C}\ll_{\log}1+B/\sqrt d,\qquad
                  d\ll_{\log} q^2/B^2, \tag{G3}
```

因为 $`B^2/q\gg X^{2\eta}`$。没有要求最短向量在环境整数格本原。

把 (G3) 放回 §6，在 $`D_0\asymp d,H_0\asymp h`$ 时有

```math
\rho^2U^3\ll_{\log}\frac{R^2 D_0 H_0^3}{A^2}
 \ll_{\log}\frac{R^7}{A^2 B^2}\ll_{\log}R^7/X=o(1),\qquad
 \frac{R D_0 H_0}{A}\ll_{\log}\frac{R^4}{B\sqrt X}
 \ll_{\log}R^{7/2}/\sqrt X.
```

两者均有固定幂余量，故允许其后取足够小的除数界指数。$`\min(1,h/d)`$ 可用，原 $`h^2/d`$ 也足够。小 $`h`$ 的重缩按 §6。这样消除了 $`B=R^{3/4}`$ 附近的旧共线损失。

#### G3　五列行列式与五方向的共同交点

若 $`B\le R^{1/3}X^\eta`$，则 $`K\gg R^2X^{98\eta}`$，$`A\gg R^{10/3}X^{99\eta}`$。原 §7 所用的三点、全体精确恢复和像盘分离的不等式都成立。余下

```math
R^{1/3}X^\eta<B\le R^{1/2}X^\eta,\qquad
 K\gg R^{5/3}X^{98\eta},\quad
 A\gg R^{19/6}X^{99\eta},\quad
 \Delta=Z_+/(RK)\ll R^{-8/3}X^{-97\eta}.
```

由 $`B\gg X^{10\eta}`$ 知 $`R\gg X^{18\eta}`$。按 §7.1 取带见证的原始方向和标签，令 $`H=\lfloor R^{1/12}\rfloor`$。存在一个边长 $`H`$ 的方盒，其中有 $`\delta_0 H^2`$ 个标签，$`\delta_0\gg L^{-C_5}`$。选定五个原始方向

```math
(1,0),(0,1),(1,1),(1,2),(1,3).
```

每族平行格线在方盒内至多 $`5H`$ 条，因为 $`\det(e,w)`$ 的取值长度小于 $`4H`$。任两方向绝对行列式在 1 和 3 之间。称原盒中有至少 $`\delta_0 H/100`$ 个标签的线稠密。逐族删掉非稠密线上的点，总共删掉至多 $`\delta_0 H^2/4`$。以下仍在**原**稠密线上分析，参数取首个盒内格点为零，按原始方向递增。每条线有
$`y_j=T_0+\lambda j+\epsilon_j,\ \lvert\epsilon_j\rvert\le\Delta,\ 0\le j\le H`$，$`\lambda=t\cdot e`$，标签约分母 $`\le2R`$。

任取五点，以列 $`1,j,j^2,y_j,jy_j`$ 作行列式。后两列减去前三列组合后变为 $`\epsilon_j,j\epsilon_j`$。故绝对值 $`\le5!H^4\Delta^2`$。乘五个标签分母后为整数，而

```math
(2R)^5 5!H^4\Delta^2\ll X^{-194\eta}=o(1).
```

所以全矩阵秩至多 4。存在整系数多项式 $`P,Q`$，$`\deg P\le2,\deg Q\le1,\ Q\ne0`$，使 $`Q(j)y_j=P(j)`$。从极大非零子式及一个额外列的关系可取系数为 $`X^{O(1)}`$（逐行清分母，实提升下 $`\lvert y_j\rvert\ll B`$，矩阵列数固定）。$`Q=0`$ 会使二次多项式在超过两点消失。约去多项式公因子，清分母并取联合本原整系数，至多舍弃一个共同根。高度仍为 $`X^{O(1)}`$，因为至多除一次整本原线性因子，比较首项和常数项或用一次长除法即得。现 $`P,Q`$ 在 $`\mathbb Q[j]`$ 上互素。若 $`P=0`$，取 $`Q=1`$。

**高度下降的细节。** 存在非零整数 $`M_0\ll X^{O(1)}`$ 使每个 $`g_j=(P(j),Q(j))`$ 整除 $`M_0`$。常数 $`Q`$ 取 $`\lvert Q\rvert`$，线性 $`Q=aj+b`$ 取 $`\lvert a^2P(-b/a)\rvert`$，由代入 $`aj=-b\bmod g_j`$ 可知。对固定 $`g\mid M_0,\ g>X^\eta`$，若三个这样的参数 $`j_i`$ 有 $`g\mid P(j_i),Q(j_i)`$，Vandermonde 矩阵的伴随矩阵说明 $`g`$ 整除行列式乘 $`P,Q`$ 每个系数。联合本原性使 $`g\mid\prod_{i<k}(j_i-j_k)`$。故长度 $`<g^{1/3}`$ 的区间至多两点。坏点数
$`\ll\tau(M_0)(1+H X^{-\eta/3})=o(HL^{-C_5})`$。
其余点满足 $`\lvert Q(j)\rvert\le2R X^\eta`$，以及

```math
\lvert P(j)-(T_0+\lambda j)Q(j)\rvert\le2R X^\eta\Delta .
```

从这些点选三个两两相隔 $`\gg H L^{-C_5}`$ 的参数，按序取首、中、末即可。对次数至多 2 的多项式用 Lagrange 公式，在 $`j/H`$ 坐标中系数至多 $`O(L^{2C_5})`$ 倍的三个值上界。故令 $`n=\deg Q\in\{0,1\}`$，有

```math
1\le \lvert Q_n\rvert\ll_{\log} R X^\eta/H^n,\quad
 \lvert P_{n+1}-\lambda Q_n\rvert\ll_{\log} R X^\eta\Delta/H^{n+1}.
```

当 $`n=0`$ 时，另有 $`\lvert P_2\rvert\ll_{\log} R X^\eta\Delta/H^2=o(1)`$，故 $`P_2=0`$，这条线的保留标签严格仿射。对所有原稠密线，还要删去约分时的共同根和 $`g_j>X^\eta`$ 的点。每条线删除 $`o(\delta_0 H)`$，五族的总删除 $`o(\delta_0 H^2)`$。故存在交点 $`w_*`$ 在五条稠密线上同时幸存。令其既约标签分母为 $`v\le2R`$。

**分支一，有至少两条仿射线。** 对这两条线，常数分母 $`Q`$ 的绝对值是 $`v g_j\le v X^\eta`$。两斜率与真实值误差至多 $`2\Delta`$，取同线任意两保留点作差即可。用两个方向解斜率方程得到 $`t_0=p/u`$，$`u\le3v X^{2\eta}`$，且 $`\lvert t-t_0\rvert\ll\Delta`$。于是

```math
2Ru(B\lvert t-t_0\rvert+\Delta)\ll R^2 X^{2\eta} B\Delta=o(1).
```

这说明全部所选方向，不限于盒内，均有 $`t_0\cdot w=y_w`$。此处分母上的常数 3 会在两分支合并后统一处理。

**分支二，有至少四条一次分母线。** 选其中四条，斜率方向为 $`e_i`$。因为 $`n=1`$，将 $`P_2/Q_1`$ 既约为 $`a_i/m_i`$ 后有

```math
1\le m_i\le M\ll_{\log} R^{11/12}X^\eta,\qquad
 \lvert m_i(t\cdot e_i)-a_i\rvert\le\mathcal E\ll_{\log} R^{-11/6}X^{-96\eta}.
```

关键是同时得到了 $`H^{-1}`$ 的分母节省及 $`H^{-2}`$ 的误差节省。任意三方向的行列式关系
$`\det(e_j,e_k)e_i+\det(e_k,e_i)e_j+\det(e_i,e_j)e_k=0`$
中，把真实斜率换成有理斜率再乘 $`m_i m_j m_k`$，得到模至多 $`9M^2\mathcal E=o(1)`$ 的整数。故所有关系精确成立。用任两条斜率求解，得到同一个有理 $`t_0=p/u`$。

将四个分母重排为 $`M_1\ge M_2\ge M_3\ge M_4`$。任两条方向的逆矩阵公式给 $`u\mid6\,\mathrm{lcm}(m_i,m_j)`$。所以 $`u'=u/(u,6)`$ 整除任一对分母的最小公倍数。每个素数上至少三个分母具有不低于 $`v_p(u')`$ 的赋值，否则有两条不够。因而

```math
(u')^3\mid M_1M_2M_3M_4,\qquad
 u\le6 M^{4/3},\qquad u/M_2\le6 M^{1/3}.
```

用最大两分母的方向解实误差系统，$`u\lvert t-t_0\rvert\ll M^{1/3}\mathcal E`$。于是

```math
2Ru B \lvert t-t_0\rvert\ll_{\log}
 R^{1+1/2+11/36-11/6}X^{(1+1/3-96)\eta}
 = R^{-1/36} X^{-(94+2/3)\eta}=o(1),
 \qquad
 2Ru\Delta\ll_{\log}R^{1+11/9-8/3} X^{(4/3-97)\eta}=o(1).
```

非零差至少 $`1/(2Ru)`$，故又有 $`t_0\cdot w=y_w`$ 对全部所选方向成立。

**两分支合并。** 取 $`t_0=p/u`$ 既约。若 $`u>2R X^{2\eta}`$，每个标签分母 $`v_w\le2R`$ 是 $`u`$ 的因子，$`d=u/v_w>X^{2\eta}`$，且 $`p\cdot w=0\bmod d`$。由 §7.3 的指数 $`d`$ 格点界，所选方向的总数满足

```math
\#\{w\text{ 所选}\}\ll\tau(u)(1+B^2X^{-2\eta})=o(B^2L^{-C_5}),
```

因为 $`u\le X^{O(1)}`$，矛盾。故 $`u\le2R X^{2\eta}`$。再用所有方向的最大行列式得 $`\lvert t-t_0\rvert\ll L^{C_5}\Delta/B`$，即 (7.1) 的宽窗版本。§7.2–7.3 后续用 $`A\gg R^2`$、$`2q\rho U^2=o(1)`$、$`U Z_+L^{C_5}/K=o(1)`$，在此由 $`A\gg R^{19/6}X^{99\eta},K\gg R^{5/3}X^{98\eta}`$ 保证。引理 G 得证。

**几何参数的精确消元。** $`B=R^{1/2}`$ 时令 $`H=R^\delta,\sqrt X=R^\lambda`$，则 $`\Delta`$ 的极限指数为 $`1-\lambda`$。五列行列式要 $`2\lambda>7+4\delta`$。若只各选一条横、纵、斜线，按最坏 $`n=0`$ 的界同时处理所有斜率，则 $`m\ll R,\mathcal E\ll R^{2-\lambda-\delta}`$，一致性要 $`\lambda>4-\delta`$。三个分母用 $`u/M_2\ll M^{1/2}`$ 可得相同的精确恢复条件。两条相交于 $`\delta=1/6,\lambda=23/6`$，故该简版上确界为 $`3/23`$。

五方向法在分支二的一致性要 $`\lambda>4-4\delta`$。恢复时 $`2RuB\lvert t-t_0\rvert`$ 与 $`2Ru\Delta`$ 分别要求 $`\lambda>23/6-7\delta/3`$ 和 $`\lambda>10/3-4\delta/3`$。分支一要求 $`\lambda>7/2`$。前两条主限制

```math
\lambda>\max(7/2+2\delta,\ 4-4\delta)
```

在 $`\delta=1/12`$ 达到下确界 $`11/3`$，其余各条均更弱。G1 和 G2 的接口只要求 $`\lambda>7/2`$ 以排除秩三和控制修正的共线费用。故本组充分条件给 **$`3/22`$**。更高次数的列 $`1,\ldots,j^n,y,\ldots,j^{n-1}y`$ 仅从行列式得到 $`H^{n^2}\Delta^n R^{2n+1}=o(1)`$，即 $`\lambda>3+1/n+n\delta`$。单凭这条不能保证每条非仿射线的分母次数都取到最高值。无论如何，以下分解支持的第二个 LP 还有独立的 $`3/22`$ 限制。

### 路线 4　固定剩余类、可分解模数及权重

固定 $`a`$ 并不消除 $`d\bmod q`$ 的逆元。素数模上可用的圆锥点数 $`q-\chi_4(q)`$ 甚至与单位 $`a`$ 无关。普通素数的良可分权定理也不能吸收依赖被计整数的坐标表示数。这里使用第 0 节给定的分解支持，简称条件 (F)。若 $`\lambda=\lambda_1*\lambda_2`$，且 $`\lvert\lambda_i(n)\rvert\le\tau(n)^C`$，则 $`\lvert\lambda(q)\rvert\le\tau(q)^{2C+1}`$。因此只须对该支持上的绝对误差求和，根本不需要将取绝对值后的权再分解。

### 路线 5　把第二个模因子留在直线和内

#### 5A　有限域算子引理

设 $`p`$ 为充分大的奇素数，$`a\in\mathbb F_p^*`$，$`N(x)=x_1^2+x_2^2`$。在 $`\mathbb F_p^2`$ 的概率空间中记 $`J f=\mathbb E f`$，

```math
K_a f(x)=\mathbb E_y\,p\,\mathbf{1}_{N(x)N(y-x)=a}f(y).
```

则一致地

```math
\lVert K_a-J\rVert_{2\to2}\ll p^{-1/8}. \tag{E}
```

以下证明包括各向同性差向量和非满秩行。在通常矩阵记法 $`K_a`$ 的非零元素是 $`1/p`$，$`J`$ 的元素是 $`p^{-2}`$，概率归一化不影响算子范数。记 $`U=\{x:Nx\ne0\}, b_x=a/Nx`$ 对 $`x\in U`$。零行数 $`O(p)`$，其余行和为 $`1-\chi_p(-1)/p`$。所以 $`\lVert K_a J-J\rVert\ll p^{-1/2}`$，也有 $`\lVert J K_a^*-J\rVert\ll p^{-1/2}`$。

考察 $`K_a K_a^*`$ 的 $`(x,z)`$ 元。对 $`x,z\in U,\ D=N(x-z)\ne0`$，两圆的公共点数是

```math
1+\chi_p(\mathcal D_x(z)),\quad
 \mathcal D_x(z)=4Db_x-(D+b_x-b_z)^2
                =4b_x b_z-(D-b_x-b_z)^2 .
```

的确，对 $`v=y-x`$ 给定了 $`Nv=b_x`$ 和 $`2v\cdot(z-x)=D+b_x-b_z`$，投影及垂直投影的变换可逆。若 $`x\ne z,D=0`$，线方向是非零各向同性向量，仿射线上范数是一次或常数。常数时该直线在其自身垂直方向上过原点，范数为零，故至多一个交点。对角有 $`O(p)`$ 个交点。令

```math
\mathcal H(x,z)=p^{-2}\mathbf{1}_U(x)\mathbf{1}_U(z)\chi_p(\mathcal D_x(z)),
```

在 $`U`$ 外定义为零。于是

```math
K_aK_a^*=J+\mathcal H+O_{\mathrm{op}}(p^{-1/2}).
```

零行列的常数矩阵误差用 Hilbert–Schmidt 范数 $`O(p^{-1/2})`$，对角误差 $`O(p^{-1})`$，各向同性非对角每行列至多 $`O(p)`$ 个 $`O(p^{-2})`$ 元，用行列和界。

断言对固定 $`x\in U`$，除至多 $`O(p)`$ 个 $`x'\in U`$ 外，

```math
\left\lvert\sum_{z\in U}\chi_p(\mathcal D_x(z)\mathcal D_{x'}(z))\right\rvert
                                                     \ll p^{3/2}. \tag{E1}
```

为证明，把 $`z`$ 按 $`Nz=s\ne0`$ 分层。在代数闭包中以 $`i^2=-1`$ 写
$`x=(u,v)=(x_1+ix_2,x_1-ix_2)`$，故 $`uv=Nx\ne0`$。令 $`z=(Z,s/Z)`$ 采用同样坐标。则

```math
D=uv+s-vZ-us/Z,\qquad
 \mathcal D_x(z)=4b_x a/s-(uv+s-vZ-us/Z-b_x-a/s)^2.
```

乘 $`Z^2`$ 后得到首项、常数项都非零的四次多项式。对一般的 $`s`$ 它的四根单，且若 $`u\ne u',v\ne v'`$，与 $`x'`$ 对应的四根不交。这里给出严格的专化论证。取 $`s`$ 为不定元，在 $`\overline{\mathbb F}_p((s^{-1/2}))`$ 内这四根由两个方程给出

```math
v Z^2-[s+uv-b_x-a/s\ \pm 2\sqrt{b_x a/s}]Z+us=0.
```

两方程不能有共同非零根，每个判别式首项为 $`s^2`$，因 $`p`$ 奇可对首项为 1 的单位逐项开平方。每个方程一个根首项 $`s/v`$，另一根由积 $`us/v`$ 得首项 $`u`$。所以对 $`x'`$ 的两类首项均不同。清掉 $`s`$ 分母，两个判别式（指四次多项式各自的判别式）及两多项式的 resultant 均为非零、有绝对有界次数的 $`s`$ 多项式。这给至多 $`O(1)`$ 个坏 $`s`$。$`u=u'`$ 或 $`v=v'`$ 的 $`x'`$ 至多 $`O(p)`$ 个，对每一 $`x`$ 及反过来都如此。

对其余 $`s`$，光滑射影圆锥 $`Nz=s`$ 有 $`\mathbb F_p`$ 点，由 (1.1) 的精确首层数即知。过一点作直线给 $`\mathbb P^1`$ 的有理参数，仿射坐标是次数至多二的有理函数，只删 $`O(1)`$ 个参数。该参数在射影光滑圆锥上是同构（逆为过基点的方向，基点处用切线）。上面的八个不同单零点在代数闭包上保持单零，所以两判别式的乘积不是常数乘平方。乘分母的平方清分母，有限多个极点另计，Weil 二次特征和界给 $`O(\sqrt p)`$ 每层。坏层用 $`O(p)`$，即证 (E1)。该论证对 $`-1`$ 为非剩余也有效，代数闭包坐标仅用于检验是否为平方，求和参数仍定义在 $`\mathbb F_p`$。

于是 $`\mathcal H\mathcal H^*`$ 每行绝对和
$`\ll p^{-4}(p^2 p^{3/2}+p\cdot p^2)\ll p^{-1/2}`$，列同。得 $`\lVert\mathcal H\rVert\ll p^{-1/4}`$。展开 $`(K_a-J)(K_a-J)^*`$，用上面的三个误差，得到范数 $`O(p^{-1/4})`$，开方即 (E)。同一估计适用于转置。

#### 5B　分解引理和第一次平方

考虑同一矩形及 $`q=rs`$，其中 $`r\sim R_0,s\sim S`$ 各在一个倍增块。每个 $`q`$ 至多选择一次。设对某固定 $`\kappa>0`$

```math
S\gg X^\kappa,\quad K_r=A/(R_0 B)\gg X^\kappa,\qquad
                    B\gg R_0 S^2 X^\kappa. \tag{S}
```

沿用 §4 的条件，特别是共同的 $`\alpha(z)`$ 满足 (1.3)，支撑在 $`\lvert z\rvert\asymp A`$ 且模至多 1。另需 (2.2) 中 $`\beta(w),\lambda(\ell)`$ 对所有 $`s`$ **相同** 的事实，允许乘单独模数相位。下文先假设 $`s`$ 平方自由，所有素因子 $`>P=L^D`$，且 $`(r,s)=1`$。一般情形在 5E 还原。目标为 $`\sum_{r,s}\lvert C_{rs}\rvert\ll_j X L^{-j}`$。为处理中心项，另假定 $`R_0\le X^{\theta_0}`$，$`\theta_0<1/8,\ A^2\gg X^{1/2+\theta_0+c}`$。以下应用会满足此条件。

记 $`\lvert\eta_{rs}\rvert\le1`$ 吸收相位和未选模数的零权。写 $`M_m(z,w)=\mathbf{1}_{NzNw=a_m(m)}`$，其中对一对 $`r,s`$，两个局部目标均由同一个 $`a_{rs}`$ 约化。**重要区别**是 $`a_{rs}\bmod r`$ 可以随 $`s`$ 变化。如果先规定模 $`r`$ 的类不变，才能只按 $`(r,w,\gamma,\ell)`$ 做一次 CS。下面先证明这个一致剩余类版本，再检查一般最大化版本的量词。

假定在此分组内 $`a_{rs}=a_r\bmod r`$ 固定，并且每个被选 $`rs`$ 上均为单位。模 $`s`$ 的局部值可任意。因 CRT，

```math
\sum_s\eta_{rs} M_r M_s
 =M_r\sum_s\eta_{rs}/s+
 M_r\,U_r(z,w),\qquad U_r(z,w)=\sum_s\eta_{rs}\big(M_s(z,w)-1/s\big).
```

这是代数分拆，$`1/s`$ 并未声称是精确均值。第一项系数 $`\ll1`$，用 §4 对模数 $`r`$ 的结论（$`R_0`$ 较小，以上中心项条件保证其有效）。第二项按 $`(r,w,\gamma\bmod r,\ell)`$ 做 (4.1)。沿线时 $`U_r`$ 只放进被平均的序列，**不与步长 $`rw`$ 交换**。旋转后 $`Nw`$ 不变，故 $`U_r`$ 仍用同一范数公式。总和守恒给剩余量的平方至多

```math
\ll_{\log} R_0 AB^3 K_r\,\mathcal V,\qquad
 \mathcal V=\sum_{r,w}\lVert P_{rw}( M_r\,\alpha\, U_r(\cdot,w))\rVert_2^2 .
```

$`P_{rw}`$ 的核对整个块共用 $`K_r`$。目标是 $`\mathcal V\ll_j A^2B^2L^{-j}`$。对每个 $`r`$ 单独证 $`\ll_j A^2 B^2 L^{-j}/r`$ 即可。先借正性将原始 $`w`$ 的环带和扩大到全部整数 $`w`$ 并加 $`g(w/B)`$，$`g`$ 为固定非负光滑紧支撑权，在原环带上 $`\ge1`$。此后才展开平方，不再有方向本原条件。写 $`\omega_c=\sum_k p_k p_{k+c}`$，则
$`\omega_c\ge0,\sum_c\omega_c=1,\omega_c\ll1/K_r,\ \lvert c\rvert\ll K_r`$。固定 $`r`$ 的放大量精确为

```math
\sum_c\omega_c\sum_{z,w}g(w/B)M_r(z,w)
 \overline{\alpha(z)}\alpha(z')\,\overline{U_r(z,w)}U_r(z',w),
 \qquad z'=z+crw. \tag{D}
```

因为 $`M_r(z',w)=M_r(z,w)`$。$`\alpha`$ 可为任意模 $`\le1`$ 的共同支撑序列。以下 $`\mathcal S_r\subset(S,2S]`$ 表示所选 $`s`$ 集合，所有估计允许删去任意成员。

#### 5C　对角与有公共素因子的项

展开 $`s,s'`$，记 $`g_0=(s,s')`$，$`m=[s,s']`$，
$`D_s(z,w)=M_s(z,w)-1/s`$。在 $`\lvert z\rvert\ll A, \lvert w\rvert\ll B`$ 上，$`r m\ll R_0 S^2\ll B\ll A`$。可将绝对值放大并按 $`r m`$ 整盒计数，模 $`r`$ 的密度由 (1.1) 至多 $`L^{O(1)}/r`$，模 $`m`$ 则用 CRT。以下局部上界连同 $`D_s`$ 的减项一并证明。

对 $`p\mid s`$ 而 $`p\nmid s'`$，均匀 $`z,w\bmod p`$ 有
$`\mathbb P(M_p(z,w)=1)\le(p+1)/p^2`$，先固定 $`w`$ 即知。只出现在 $`s'`$ 时亦然，因为 $`(z,w)\mapsto(z+crw,w)`$ 双射。若 $`p\mid g_0,\ p\nmid c`$，两个条件在模 $`p`$ 规定

```math
Nz=a_s/Nw,\qquad N(z+crw)=a_{s'}/Nw,\qquad Nw\ne0 .
```

相减给一个线性投影值，法向量 $`w`$ 范数是单位且 $`2cr\ne0\bmod p`$。由 §5 的投影变换每个 $`w`$ 至多两解，密度 $`\le2/p^2`$。若 $`p\mid c`$，用单个条件得 $`\le(p+1)/p^2`$。把
$`(M_s+1/s)(M_{s'}+1/s')`$ 展开为四项分别相乘，单素数和删去某条件的局部界均包含在下式内

```math
\sum_{\substack{\lvert z\rvert\ll A\\ \lvert w\rvert\ll B}}
 M_r \lvert D_s(z,w)D_{s'}(z',w)\rvert
 \ll_{\log}\frac{A^2 B^2}{r}\,
            \frac{2^{\omega(g_0)}(c,g_0)}{ss'}. \tag{B}
```

$`\omega(n)`$ 表示不同素因子数，$`(0,g_0)=g_0`$。局部 $`1+1/p`$ 的乘积至多固定对数幂，与粗糙度阈值 $`P`$ 无关。

当 $`c=0`$，先用

```math
\sum_{s,s'\sim S}\frac{2^{\omega(g_0)}g_0}{ss'}
 \le\sum_{d\le2S}2^{\omega(d)}d
       \left(\sum_{\substack{s\sim S\\ d\mid s}}1/s\right)^2
 \ll\sum_{d\le2S}\tau(d)/d\ll\log^2(2S)
```

再乘 $`\omega_0\ll1/K_r`$。当 $`c\ne0,\ g_0>1`$，对 $`c`$ 先平均，

```math
\sum_{c\ne0}\omega_c(c,g_0)
 \le\sum_{d\mid g_0}\varphi(d)\sum_{c\ne0,d\mid c}\omega_c
 \ll\sum_{d\mid g_0}\varphi(d)/d\le\tau(g_0).
```

没有 $`1/K_r`$ 的额外常数项，因为只数非零倍数。$`g_0>P`$，故这部分相对费用至多对数倍的
$`\sum_{d>P}\tau(d)^2/d^2\ll P^{-1/2}`$，由对 $`g_0=d`$ 用 $`d\mid s,s'`$ 上界和 $`\tau(d)^2\ll d^{1/2}`$ 得到。若 $`g_0=1,\ (c,ss')>1,\ c\ne0`$，按共同素数并上界，每个 $`p>P`$ 同时出现在 $`c`$ 和 $`s`$ 或 $`s'`$ 的权至多 $`O(p^{-2})`$，总费用 $`O(1/P)`$。因此余下只需

```math
c\ne0,\quad (s,s')=1,\quad (c,ss')=1 .
```

注意 $`s=s'`$ 已完全由坏对估计包括。

#### 5D　互素的非对角

固定一组上述参数，$`m=ss'`$。模 $`s`$ 下 $`cr`$ 可逆，$`w=(z'-z)/(cr)`$，故

```math
sD_s(z,w)=s\mathbf{1}_{Nz N(z'-z)=a_s(cr)^2(s)}-1 .
```

模 $`s'`$ 下是相同形式的转置。把 $`z,z'`$ 当独立剩余类。以概率计数，第一核算子为
$`\bigotimes_{p\mid s}K_{a_p}-\bigotimes_{p\mid s}J_p`$，其中 $`a_p`$ 为相应非零局部参数。由 (E) 和张量积范数乘法，展开或逐个望远镜求差得

```math
\left\lVert\bigotimes K_{a_p}-\bigotimes J_p\right\rVert
 \le\prod_{p\mid s}(1+C p^{-1/8})-1
 \ll L P^{-1/8}
```

只需 $`D>16`$，因为素因子个数 $`O(L)`$。$`s'`$ 同理。由 CRT 这两个核的逐点乘积是在两组**不同坐标**上的张量积。故 $`D_s(z,w)D_{s'}(z',w)`$ 作为模 $`m`$ 的两端核，算子范数 $`\ll L^2P^{-1/4}/(ss')`$。单靠对核平均取绝对值会丢掉这个因子。

下面严格验证从独立剩余类到 (D) 的不完整盒转移。固定
$`\gamma=z\bmod r,\ v=w\bmod r`$ 满足 $`N\gamma Nv=a_r\bmod r`$。由 (1.1) 至多 $`O_{\log}(r^3)`$ 对。写

```math
z=\gamma+r i,\qquad z'=\gamma+r i',\qquad
 i'\equiv i+c v\bmod \lvert c\rvert r .
```

反之上述两个剩余条件给唯一整数向量 $`w=(i'-i)/c\equiv v\bmod r`$，正负 $`c`$ 一样。固定 $`i\bmod \lvert c\rvert r`$，两端 $`z,z'`$ 各自独立在步长 $`D_0=\lvert c\rvert r^2`$ 的二维整格类中。该步长与 $`m`$ 互素。将实平面划成边长 $`Y_c=\lvert c\rvert rB`$ 的方盒。因 $`\lvert c\rvert\ll K_r`$，$`Y_c\ll A`$。由 $`\lvert z\rvert\ll A,\lvert z'-z\rvert\ll Y_c`$，可用盒对至多 $`O((A/Y_c)^2)`$，每个第一盒只有有界个相邻第二盒。对每个盒对，变量的单边格长

```math
Y_c/D_0=B/r\gg m X^\kappa .
```

所以每个模 $`m`$ 二维类的格点数 $`\ll (B/(rm))^2`$。在盒对上用
$`g((z'-z)/(crB))=\int_{\mathbb R^2}\widehat g(t)e(t\cdot(z'-z)/(crB))\,dt`$
分离，$`\lVert\widehat g\rVert_1<\infty`$，$`\alpha`$ 的支撑和盒截断各属一端。对每一端按模 $`m`$ 汇总系数，再除以 $`(B/(rm))^2`$，得到两个绝对值 $`O(1)`$ 的剩余类函数。由概率空间算子界，每盒对贡献

```math
\ll(B/r)^4\,L^2P^{-1/4}/(ss').
```

没有补齐盒后仍假定 $`\alpha`$ 周期性的步骤。乘回 $`i`$ 的 $`(\lvert c\rvert r)^2`$ 种类、原剩余类对及盒对，其尺度恰为

```math
r^3 (\lvert c\rvert r)^2\left(\frac A{\lvert c\rvert rB}\right)^2(B/r)^4
                           =A^2 B^2/r .
```

对 $`s,s'`$ 用 $`\sum_{s\sim S}1/s\ll1`$，对 $`c`$ 用 $`\sum\omega_c=1`$。联合 (B) 和本段，固定 $`r`$ 的 (D) 至多

```math
\ll L^{C_0}\frac{A^2B^2}{r}
       \big(K_r^{-1}+P^{-1/2}+P^{-1}+L^2P^{-1/4}\big).
```

$`C_0`$ 与 $`D`$ 无关。按所需节省取 $`D`$ 充分大，即得 5B 的断言。这里真正省下的是跨不同 $`s`$ 的相关，核的中心取 $`1/s`$ 产生的微小偏差已在 (E) 内，未假定均值精确。

#### 5E　还原一般可分解模数、最大长度和精确 LP

先给每个 $`q\in\mathcal Q_{\theta,\sigma}(x)`$ 选一组见证 $`r_*,s_*`$，按确定规则破平局。固定一个整数 $`a`$，只对 $`(a,q)=1`$ 求和。选充分小 $`\epsilon>0`$ 用于以下严格幂余量。在 $`X\ge x(\log x)^{-H_0'}`$ 的块内一切 $`x`$ 的固定幂上界可放宽为 $`X`$ 的相应幂再加 $`\epsilon`$。取

```math
\theta-\sigma+4\epsilon<\theta_0<1/8,\qquad
 1/2+\theta_0<\alpha,\quad \beta>0,\quad
                       \alpha+\beta+3(\theta+\epsilon)<1.
```

可以使 $`\alpha>1/2+\theta_0`$ 留固定余量，因 $`\sigma>4\theta-1/2`$，且 $`\theta-\sigma<1/8`$。另取 $`\theta_1`$ 略大于 $`\theta+\epsilon`$，使 $`\theta_1<3/22`$ 且

```math
\theta+\sigma+6\epsilon<1/4-\theta_1/2.
```

以下所有“略大”均可由先选 $`\theta_0`$ 在 $`\theta-\sigma`$ 右侧充分近，再选 $`\theta_1`$ 在 $`\theta`$ 右侧充分近，最后缩小 $`\epsilon`$ 实现。

对 $`B\le X^{1/4-\theta_1/2}`$ 的矩形，$`A^2\gg X^{1/2+\theta_1}`$，以介于 $`\theta+\epsilon,\theta_1`$ 的指数用 G 对全部 $`q`$ 处理。故需新引理的正是
$`B>X^{1/4-\theta_1/2}`$ 的大方向区间。在此先把 $`s_*`$ 的所有 $`p\le P=L^D`$ 的素幂一起移到 $`r_*`$。以下两类 $`q`$ 先以绝对值估计舍去。

```math
\exists p>P,\ p^2\mid q,\qquad
      q_{\mathrm{small}}:=\prod_{p\le P}p^{v_p(q)}>X^\epsilon .
```

在每个 $`q\sim Q`$ 上，首类至多 $`O(Q/P)`$ 个。第二类令 $`\delta=1/(2D)`$，则

```math
\#\{q\sim Q:q_{\mathrm{small}}>X^\epsilon\}
 \le2Q X^{-\epsilon\delta}
      \prod_{p\le P}(1-p^{-1+\delta})^{-1}
 \ll Q X^{-\epsilon\delta}\exp(O_D(L^{1/2})).
```

由 $`\sum_{n\le P}n^{-1+\delta}\ll_\delta P^\delta`$，最后是幂小比例。对每个原矩形由 (1.1) 有 $`\lvert C_q\rvert\ll_{\log} A^2B^2/q`$，因 $`A\gg q`$，故两类均可丢。取 $`D`$ 在 5C–5D 及坏模费用所需精度之后，$`\delta`$ 随之固定，任一固定 $`D`$ 下都有此幂余量。

新分解 $`q=rs`$ 满足
$`r\le X^{\theta-\sigma+2\epsilon},s\le X^{\sigma+\epsilon}, (r,s)=1`$，$`s`$ 平方自由且全部素因子大于 $`P`$。若 $`s\le X^\epsilon`$，则 $`q\le X^{\theta-\sigma+3\epsilon}`$，原 Type II 对模数 $`q`$ 直接适用。其余按 $`r,s`$ 倍增。由 $`\alpha>1/2+\theta_0`$ 得 $`K_r\gg X^{\theta_0-\theta+\sigma-2\epsilon}`$。由大方向下界得 $`B\gg R_0 S^2 X^{2\epsilon}`$。可取共同的 $`\kappa>0`$，故 (S) 有效。对同一 $`r`$，$`a\bmod r`$ 当然固定。用 5B–5D 完成 Type II。Type I 仍用 (3.2)，零频、矩形误差、去权和最大长度由第 2、3 节原样给出。$`a`$ 可随 $`x`$ 任意变化，隐常数不依 $`a`$。即使在网格上，对未使用某一端点的模数也只需把该模相位置零。

除数有界权的还原可在最终误差上完成。实际两种计数与主项均 $`\ll_{\log}x/q`$，实际值直接用边长 $`O(\sqrt x)`$ 的盒和 (1.1)。对 $`\tau(q)\le L^M`$ 增加证明精度，对其余用
$`\sum_{q\le x^\theta}\tau(q)^C\mathbf{1}_{\tau(q)>L^M}/q \le L^{-M}\sum_{q\le x^\theta}\tau(q)^{\lceil C\rceil+1}/q\ll_C L^{O_C(1)-M}`$
（此处 $`L=\log x`$）。因此可容许任意固定除数次幂，且不引入依赖 $`s`$ 的 $`\lambda,\beta`$。

**量词的反向检查。** 若对每个 $`rs`$ 独立选 $`a_{rs}`$，(D) 的共同 $`M_r`$ 会消失。在 (4.1) 的第一平方和中若同一 $`r`$ 有 $`J_r`$ 个不同单位像，$`\gamma`$ 的预算最多涨 $`J_r`$ 倍。对素数 $`r`$ 且 $`S<r`$ 可显式令 $`a_{rs}=s\bmod r,\ a_{rs}=1\bmod s`$ 实现不同的像。各像圆锥互不相交，若逐像分别做 CS，则同一组内不同 $`s`$ 的有利交叉项可完全消失。最坏 $`J_r\asymp S`$ 时，对角要 $`K_r\gg S`$，回到 $`A\gg rsB`$。所以本改进不含逐模独立极值。对预处理后的固定分组，若每 $`r`$ 只有固定对数幂个像，可按像的序号分别作上述证明，增加对数精度即可。此拓展要求在实际分组后检验相容性。

**LP 证书。** 忽略可任意小的严格余量，上界系统为

```math
\alpha>1/2+\theta-\sigma,\quad\beta>0,\quad
 \alpha+\beta+3\theta<1,\quad
 \theta-\sigma<1/8,\quad
 \theta+\sigma<1/4-\theta/2,\quad \theta<3/22.
```

前三式给 $`\sigma>4\theta-1/2`$，它在 $`\theta\ge1/8`$ 蕴含 $`\sigma>\theta-1/8`$。与 $`\sigma<1/4-3\theta/2`$ 合并给 $`\theta<3/22`$。分解条件与几何引理 G 的独立上确界均为 **$`3/22`$**。给定 $`\sigma`$ 时，是

```math
\min\{(1/2+\sigma)/4,\ 1/8+\sigma,\ (1/2-2\sigma)/3,\ 3/22\}
```

并要求 $`0<\sigma<\theta`$。取 $`\sigma=1/22,\theta=3/22-\delta,\ \delta>0`$，可用 $`\alpha=13/22,\beta=\delta`$。此时 $`\alpha-(1/2+\theta-\sigma)=\delta,\ 1-(\alpha+\beta+3\theta)=2\delta`$，且 $`1/4-3\theta/2-\sigma=3\delta/2`$。故并非仅有形式交点。比如 $`\theta=13/100`$ 严格超过 $`1/8`$。此集合不涵盖一般的大素数模数，不能将遗漏模数按“几乎所有”的口径免费丢弃。

#### 5F　直接令第一个因子为一

若在 (D) 中取 $`r=1,s=q`$，(5D) 的端点长度要求 $`B\gg Q^2X^\kappa`$。与旧方法 $`B\le X^{1/4-\theta/2}`$ 拼接，只到 $`\theta<1/10`$。不完整盒若只用最大重数与总点数的几何平均，两边合付 $`O((1+qq'/B)^2)`$。临界 $`Q=X^{1/8}, B=X^{3/16}`$ 约付 $`Q`$，两个素数上的 (E) 合计只省 $`Q^{1/4}`$。

### 路线 6　Hooley、DFI、Tóth 和 Merikoski 的根分布能否代换 (3.2)

[DFI](https://annals.math.princeton.edu/1995/141-2/p08) 和 [Tóth](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937) 的素数模等分布不能处理截断 Möbius 卷积。[Grimmelt–Merikoski](https://arxiv.org/pdf/2505.00493#page=2) 的小系数或平方自由限制也要逐项检查。把 $`d`$ 换成 $`dq`$ 会把非零单位条件错换为 $`q\mid n`$。保留 $`q`$ 后根方程前系数变成 $`q^2`$，谐波 $`j\ell`$ 长达 $`TqX^\epsilon`$。逐谐波对任意独立权要平方根消去甚至在 $`q=1`$ 也失败。分裂素数模两根和为 $`2\cos v`$，$`\max(\lvert\cos v\rvert,\lvert\cos 2v\rvert)\ge1/2`$，选两个谐波中较常命中的一个并匹配权符号就得到 $`\gg T/\log T`$。

**定量需求和 LP。** 假如对实际系数，固定 $`q,\ell,j`$ 的 $`d,\nu`$ 和在剥离光滑因子后有

```math
\ll X^\epsilon \rho_\ell(q,a_q) T^\omega q^\nu
```

的界（此处指数 $`\nu`$ 与根符号无关），在 $`j,\ell`$ 上逐项取绝对值会给总余项

```math
\ll X^{O(\epsilon)}\,Y Q^{1+\nu}D^\omega .
```

因为每模的因子为 $`Y/(Tq)`$，$`j`$ 数约 $`Tq/Y`$，$`\sum_{\ell\ll Y}\rho_\ell\ll_{\log}Y`$。因此需
$`\omega(\alpha+\beta)+(1+\nu)\theta<1/2`$。若 $`\omega\ge0,\nu\ge0`$，配普通直线法及 G 的精确上确界为

```math
\min\left\{\frac{1-\omega}{2(1+\nu+\omega)},\
             \frac1{2(1+\nu+4\omega)},\ \frac3{22}\right\}
```

（需 $`\omega<1`$）。要严格超过 $`1/8`$，两个 Type I 角点同时要求 $`5\omega+\nu<3,\ 4\omega+\nu<3`$。即使没有 $`q`$ 代价也需要 $`\omega<3/5`$。理想 $`\omega=1/2,\nu=0`$ 给 $`3/22`$，若移除 G 限制给 $`1/6`$。这些是条件消元，不是 DFI 或 Merikoski 已给的界。

### 六路判决表

| 改动 | 精确结论或反例 | 证明状态 |
|---|---|---|
| 1　联合取样、Weil 展开 | 原 CS 仍为 $`k=3`$，真实 $`\mathrm{I}(\xi)`$ 的收益由 (L1) 给出 | 原界已证，新的联合取样未证 |
| 2　换边、HB、Buchstab | 直接交换仍为 $`1/8`$，无偿提供全部中心化后的尺寸模型见路线 2 | 正权零频反例已证，新中心化未证 |
| 3　不完整圆锥、五列行列式 | Type II 几何 $`3/22`$，普通 Vaughan 总体 $`1/8`$ | 引理 G 已证 |
| 4　固定类及分解支持 | 固定类、指定分解支持 $`3/22`$，可带除数有界权 | 由路线 5 已证 |
| 5　跨模线平方、有限域圆锥算子 | (E)，(S)。分解和几何两处同时给 $`3/22`$ | 分解支持内已证，全模数色散仍缺 |
| 6　逐谐波根分布 | 需 $`5\omega+\nu<3`$，平方根理想模型移除几何约束后 $`1/6`$ | 黑箱代入不成立 |

严格说，只有显式反例所针对的加强命题被否决。其余不等式是给定估计组合的边界。没有证明 FI 分布本身在 $`1/7,1/6,1/5`$ 处失效，也没有给出那些指数的定理。

### 推论 C 的证明

证明如下。选固定 $`\theta'>\theta`$ 充分接近，使 $`\theta'<3/22`$ 且 $`[b_1,b_2]`$ 仍严格包含在 (F) 对 $`\theta'`$ 的允许范围内。以长度不超过 $`\theta'-\theta`$ 的有限个区间覆盖 $`[b_1,b_2]`$，端点均在其中。每个区间取右端为 $`\sigma`$。若 $`\log_x s`$ 在该区间，则 $`s\le x^\sigma,\ q/s\le x^{\theta-(\sigma-(\theta'-\theta))}=x^{\theta'-\sigma}`$。所以只需把定理 B 的有限个非负上界相加。

为核对规模，只数区间内为素数的 $`s`$。记 $`Q=x^\theta`$，则最高块中这样的带标记分解数为

```math
\sum_{\substack{x^{b_1}\le p\le x^{b_2}\\p\ {\mathrm{prime}}}}
 \left(\lfloor Q/p\rfloor-\lfloor Q/(2p)\rfloor\right)
   =\tfrac12 Q(\log(b_2/b_1)+o(1)).
```

这是素数倒数和定理和 $`x^{b_2}=o(Q)`$ 的直接结果。每个 $`q`$ 至多重复 $`\lfloor\theta/b_1\rfloor`$ 次。若另要求与某个固定非零整数 $`a`$ 互素，只须在余因子计数中用容斥，主项再乘 $`\varphi(\lvert a\rvert)/\lvert a\rvert`$，误差每素数 $`O_a(1)`$。因此正比例断言成立。这个计数断言对于无大小限制、随 $`x`$ 变化的 $`a`$ 不要求一致。误差定理本身对共同的 $`a`$ 一致。

## 6　从分布定理到五条推论

把 $`x`$ 也记作 $`X`$ 时，所说比例均在不同的 FI 素数中取。以下有两类上界。原根问题中，丢掉少数例外只须比 $`x/L^2`$ 小。在已经筛过一次的粗糙子族中，还得再省一个对数。把这两个尺度写在纸的两边，就能看清为什么平方根窗口需要再筛一次。

简记 $`P(x)=\pi_F(x),\ G(d,c)=g(d;c),\ U(x)=\Psi(1)I(x)/2,\ C=\kappa_0`$，$`\nu_q`$ 为赋值，$`\pi_{\mathrm{FI}}(I;d,c)`$ 数区间 $`I`$ 内落在该类的不同 FI 素数。
则 $`P(x)=U(x)+O_J(xL^{-J})\sim Cx/L^2`$。不能把积分的首项代入一个要求任意对数节省的误差式。设 $`I=[1,x]`$ 或 $`(x/2,x]`$，$`P_I=\#(\mathcal P_{\mathrm{FI}}\cap I)`$。所用的无权形式为

```math
E_I(d)=\max_{(c,d)=1}\lvert\pi_{\mathrm{FI}}(I;d,c)-P_I G(d,c)\rvert,\qquad
 \sum_{d\le x^\theta} E_I(d)\ll_{\theta,A}P_I L^{-A},
 \quad 0<\theta<1/8,\quad A>0. \tag{0.1}
```

在两个端点作差时先稍微增大水平。把 $`x`$ 替换为 $`2x`$ 也给 $`(x,2x]`$ 的同一形式。用 $`P_I`$ 替换积分合法，因为 $`\sum_{d\le x}\max_{(c,d)=1} G(d,c)\ll L^{O(1)}`$，以下局部式给出此界。

CRT 给出乘法性。对奇素数 $`r\nmid c`$，单位圆锥共有 $`r-\chi_4(r)`$ 个点，删去第一坐标为零的 $`1+(c/r)`$ 个点，逐层提升每点有 $`r`$ 个原像。于是

```math
G(r,c)=\frac{1-(c/r)/(r-1-\chi_4(r))}{r-1}
       =\frac1r+O(r^{-2}),\qquad
 G(r^j,c)=r^{1-j}G(r,c). \tag{0.2}
```

这里 $`(c/r)`$ 为 Legendre 符号。最小的惰性、分裂素数分别为 3、5，因此 $`0<G(r,c)<1`$，对任意奇 $`M`$ 和单位 $`c`$ 都有 $`H(M,c)>0`$。模奇 $`M`$ 的类本身没有指定模 8 条件。与 $`5\bmod8`$ 合并后应写模 $`8M`$，密度为 $`G(M,c)/2`$。对奇 $`c`$，

```math
G(2,c)=1,\qquad G(2^j,c)=2^{2-j}{\mathbf{1}}_{c\equiv1(4)}\quad(j\ge2).
 \tag{0.3}
```

定理 A 已容许固定次除数权。固定预筛模 $`M`$ 只把互素的 $`d`$ 换成 $`Md`$，每模并取 $`O(B^{\omega(d)})`$ 个类也可由除数权吸收。
**经典筛的约定。** 若平方自由 $`d`$ 的被筛项为 $`X_0 h(d)+R_d`$，$`0\le h(r)<1`$ 且满足维数 $`\kappa`$ 的乘积条件

```math
\prod_{w\le r<z}(1-h(r))^{-1}
 \le(\log z/\log w)^\kappa(1+O(1/\log w)),\qquad 2\le w<z,
```

则记 $`V(z)=\prod_{r<z}(1-h(r))`$。使用基本引理的上下界权，支撑在 $`d\le D`$，系数有界或有固定次除数界，主项 $`X_0 V(z)(1+O_\kappa(e^{-c_\kappa s}))`$，$`s=\log D/\log z`$ 足够大，误差再加支撑内的加权 $`\lvert R_d\rvert`$ 之和。下文所需乘积条件都由 Mertens 定理或其模 4 版本给出。维数一时还使用 Jurkat–Richert 线性筛，下、上主系数为 $`f(s)+o(1), F(s)+o(1)`$，在所用的固定紧区间一致，其中

```math
f(s)=0\ (s\le2),\qquad
 f(s)=2e^\gamma\log(s-1)/s\ (2<s\le4),\qquad
 F(s)=2e^\gamma/s\ (0<s\le3). \tag{0.4}
```

对 $`s<1`$ 的上界可先筛至 $`D`$，再用 $`V(D)/V(z)\sim1/s`$。一般的 $`f,F`$ 用 $`(sF(s))'=f(s-1)`$ 在 $`s>3`$、$`(sf(s))'=F(s-1)`$ 在 $`s>2`$ 延拓。参见 [Brun–Hooley 基本引理，Proposition 3.1](https://arxiv.org/pdf/2608.14190#page=7)、Friedlander–Iwaniec, *Opera de Cribro*, Chs. 6, 11，及 [线性筛应用中的显式公式](https://numdam.org/item/ASNSP_2010_5_9_4_815_0.pdf#page=10)。这些是本文调用的经典筛输入。

以下第 6.1 节中的 (0.1)–(0.4) 指上述归一化及筛函数。其后第 6.2 至 6.4 节统一使用第二组局部编号。数值表中超过全模数水平 $`1/8`$ 的行均为参数比较，须另给相应分布水平。

### 6.1　单底 Artin 原根定理

写底数 $`b`$，先假定 $`b\in\mathbb Z,\ \lvert b\rvert>1`$。略去 $`p\mid b`$，设 $`i_p(b)=(p-1)/\operatorname{ord}_p b`$。对素数 $`q`$ 记坏事件

```math
\mathcal B_q:\quad q\mid i_p(b)
 \quad\Longleftrightarrow\quad q\mid p-1,\quad b^{(p-1)/q}\equiv1\bmod p
 \quad\Longleftrightarrow\quad p\text{ 在 }K_q=\mathbb Q(\zeta_q,b^{1/q})\text{ 完全分裂}.
 \tag{5.1}
```

这是循环群判据和 $`T^q-b`$ 有 $`q`$ 个不同根的判据，按 $`p\nmid bq`$ 理解。原根要求排除全部这些事件。以下把 [Hooley (1967)](https://doi.org/10.1515/crll.1967.225.209) 的**精确计数**和仅需**下界**的论证分开。

在 $`(x/2,x]`$ 中，从左到右的五段为

```math
q\le B,\quad B<q\le L^6,\quad L^6<q\le Q_-,
 \quad Q_-<q\le Q_+,\quad q>Q_+,\qquad
 Q_-=\sqrt x/L^6,\quad Q_+=\sqrt x L^2.
```

为对应公式，前两段合称 I，后三段称 II、III、IV。先核算小模预筛为什么能留下足够多的点，再算尾部。以下 (5.1) 至 (5.19) 均为本小节局部编号。

#### 第 I 段，小 $`q`$ 的真正困难

**二次部分。** 对这里的 $`p`$，$`(-1/p)=1`$，故底数 $`b,-b`$ 的原根判据相同。若 $`\lvert b\rvert`$ 为平方，所有这些素数都失败，尤其 $`-1`$ 总为平方。0 不是单位。若 $`\lvert b\rvert`$ 非平方，令 $`d`$ 为 $`\lvert b\rvert`$ 的正平方自由核。二次互反律给出

```math
(b/p)=(2/p)^{{\mathbf{1}}_{2\mid d}}\prod_{r\mid d,\ r>2}(p/r).
```

所以这是精确可算的有限同余条件。取 $`M=8\prod_{r\mid d,\ r>2}r`$，把 $`G(M,c)`$ 对满足右侧为 $`-1`$ 的单位类求和即得非平方剩余概率极限，不能一律置为 $`1/2`$。例如 2 要求 $`5\bmod8`$，概率 $`1/2`$。3 要求 $`2\bmod3`$，概率 $`2/3`$。从域的角度，$`\mathbb Q(\sqrt b)\subseteq\mathbb Q(i)`$ 恰当 $`b`$ 为正或负的有理平方（含平凡二次扩张）。即使域不包含，FI 的坐标局部权也会改变比例。

**奇数部分。** “每个奇 $`q`$ 都非阿贝尔”需要 $`b\notin\mathbb Q^{\times q}`$。例如 $`b=8,\ q=3`$ 只有圆分域，坏事件就是 $`p\equiv1\bmod3`$。对固定 $`\lvert b\rvert>1`$ 这类 $`q`$ 有限。其余奇 $`q`$ 取某个 $`r`$ 使 $`q\nmid\nu_r(\lvert b\rvert)`$。在 $`\mathbb Q(\zeta_q)`$ 上 $`r`$ 的分歧指数整除 $`q-1`$，故 $`b`$ 仍非 $`q`$ 次幂。加根后是包含全部根的 Galois 扩张，其相对群嵌入 $`\mu_q`$ 且非平凡，故次数为 $`q`$。全群在根集上忠实作用为仿射群，阶数达到 $`q(q-1)`$，从而

```math
{\mathrm{Gal}}(K_q/\mathbb Q)=\mathbb F_q\rtimes\mathbb F_q^\times .
```

交换子群正是平移群（与倍率 $`u\ne1`$ 取交换子即得任意平移），最大阿贝尔子域为 $`\mathbb Q(\zeta_q)`$。它在 2 处不分歧，故 $`F=\mathbb Q(i)`$ 与 $`K_q`$ 交为 $`\mathbb Q`$。于是 $`K_qF/F`$ 仍为同一非阿贝尔群，最大阿贝尔子扩张是 $`F(\zeta_q)/F`$。

固定 $`B_*>2\lvert b\rvert+3`$。先对 $`2<r\le B_*`$ 选 $`p\not\equiv0,1\bmod r`$，模 8 选 1 或 5，使 $`(b/p)=-1`$。若平方自由核为偶数，最后用模 8 调符号。若有奇因子 $`r\ge5`$，在该处有异于 1 的平方及非平方单位。只剩核为 3 时选 $`p\equiv2\bmod3`$。对 $`B_*<q\le B`$ 一律排除 $`p\equiv1\bmod q`$。由 (0.1) 和 CRT，留下的相对质量趋向 $`c_b\prod_{B_*<q\le B}(1-G(q,1))\gg_b1/\log B`$。这里先把 $`B`$ 固定，不需任何非阿贝尔小模的精确渐近。

#### I 的后半段　用射线类筛实坐标

正比例下界还需把 $`B<q\le L^6`$ 的分裂上界从全体素数尺度降至 FI 尺度。以下使用的是上界筛，不假设 FI 的非阿贝尔等分布。

**引理。** 取 $`B`$ 大于 $`2\lvert b\rvert+3`$。对 $`B<q\le L^6`$，有

```math
\#\{p\in\mathcal P_{\mathrm{FI}}\cap(x/2,x]:\mathcal B_q\}
 \ll_b \frac{x}{L^2q(q-1)}+x^{3/4}. \tag{5.7}
```

隐常数与 $`B`$ 无关。

**证明。** 在 $`F=\mathbb Q(i)`$ 中令 $`\mathfrak t=(1+i)^3`$ 表示其生成的理想。每个奇理想有唯一生成元 $`\pi\equiv1\bmod\mathfrak t`$，因为类数为一且四个单位恰映满 $`(\mathbb Z[i]/\mathfrak t)^\times`$。其实部奇、虚部偶。除偶坐标为 2 的 $`O(\sqrt x)`$ 个例外，所求有理素数给出范数为 $`p`$ 的素理想，$`\lvert\Re\pi\rvert`$ 为素数。筛单个实部即可，无须同时筛两坐标。

对奇平方自由 $`d\le D=x^{1/100}`$，$`(d,q)=1`$，记 $`R_d`$ 为 $`F`$ 的模 $`\mathfrak t(d)`$ 射线类域。由射线类正合列及上述单位归一化，

```math
{\mathrm{Gal}}(R_d/F)\simeq(\mathbb Z[i]/d)^\times .
```

素理想类对应其上述生成元模 $`d`$，取逆的 Artin 约定不改变计数。令 $`E_q=K_qF`$。交域 $`E_q\cap R_d`$ 包含在 $`F(\zeta_q)`$ 内，因为它在 $`F`$ 上阿贝尔。$`q`$ 上每个素理想在 $`F(\zeta_q)/F`$ 全分歧（$`F`$ 在 $`q`$ 不分歧），而在 $`R_d`$ 中不分歧，故交域是 $`F`$。两侧均 Galois，合成域的群就是直积。

筛域取所有在 $`E_q/F`$ 完全分裂、范数在 $`(x/2,x]`$ 的 $`F`$ 素理想。可保留次数二素理想作上界。由 (5.1) 真样本都在其中，忽略分歧处无损。对每个 $`r\mid d`$，单位群大小 $`(r-1)(r-\chi_4(r))`$，其中纯虚单位有 $`r-1`$ 个。因此 $`\Re\pi\equiv0\bmod d`$ 的计数为

```math
\frac{\operatorname{Li}(x)-\operatorname{Li}(x/2)}{q(q-1)}
       \prod_{r\mid d}\frac1{r-\chi_4(r)}+R(d,q). \tag{5.8}
```

具体地，每个所选射线类和分裂侧的恒等元组成一个中心元素。合成域的绝对次数 $`\ll q^2d^2`$，对数判别式 $`\ll_b q^2d^2\log(2qd)`$。后者也可直接由分歧支撑在 $`2bqd`$ 及一般界
$`v_r(\Delta)\le n(1+\log n/\log r)`$
逐素数求和得到 $`O_b(q^2d^2\log^2(2qd))`$，多出的对数无影响。更精确的单对数界由两侧的相对判别式合成整除性，加上射线域导子–判别式公式（每条特征导子整除 $`\mathfrak t(d)`$）得到。用下述有效 Chebotarev 粗误差，每个 $`d`$ 至多合并 $`d^2`$ 个类，故

```math
\sum_{d\le D,\ (d,2q)=1}^{\mathrm{sf}}\tau(d)^{O(1)}\lvert R(d,q)\rvert
       \ll_b x^{1/2+o(1)}q^2D^5\ll_b x^{2/3}.
```

被筛素理想与 $`d`$ 不互素时其范数至多 $`d^2`$，不在所计区间内。若采用逆元约定，纯虚单位的逆仍为纯虚。

(5.8) 的筛维数为一，跳过 $`2,q`$ 的乘积常数一致有界。用基本引理的上界筛至 $`x^\epsilon,\ 0<\epsilon<1/100`$ 充分小。若 $`\lvert\Re\pi\rvert`$ 本身为不超过筛限的素数，按盒计数补 $`O(x^{1/2+\epsilon})`$ 个。于是得到 (5.7)。这里射线类的一致性只用于普通素理想加分裂条件的**整除计数**，没有将 $`\lvert\Re\pi\rvert`$ 为素数当成射线类条件。

#### 第 II、IV 段，先把两个端点移到安全位置

使用 [Serre 的有效 Chebotarev 定理](https://www.numdam.org/articles/10.1007/BF02698692/)（另见 [Pollack，Theorem 2.3 与 Lemma 2.4](https://arxiv.org/pdf/1404.4007#page=2) 的有理基域版本） 及其[完全分裂形式，Lemma 3.1](https://arxiv.org/pdf/2505.05601#page=5)。具体地，在上述 Dedekind ERH 下，对基域 $`\mathbb Q`$ 或 $`F`$ 上有限 Galois 扩张 $`E`$，单个共轭类的未分歧素理想计数可用主项 $`\lvert\mathcal C\rvert\operatorname{Li}(x)/\lvert{\mathrm{Gal}}\rvert`$，本文需要的粗误差为 $`O(\sqrt x(\log\lvert\Delta_E\rvert+[E:\mathbb Q]\log x)\log x)`$。对 $`K_q/\mathbb Q`$ 的恒等类必须保留除以次数的改进。除去有限的幂例外，对 $`q\le x`$ 有

```math
\#\{p\le x:\mathcal B_q\}\le\frac{\operatorname{Li}(x)}{q(q-1)}
                       +O_b(\sqrt x\log x). \tag{5.2}
```

也可把 $`K_q`$ 的素理想计数直接除以 $`q(q-1)`$ 作上界，完全分裂的每个 $`p`$ 贡献这么多范数为 $`p`$ 的理想。圆分判别式和 $`T^q-b`$ 的相对判别式界给 $`\log\lvert\Delta_{K_q}\rvert/[K_q:\mathbb Q]\ll_b\log(2q)`$，故素理想定理给同一误差。粗共轭类版本在这里不够。

**第 II 段。** 设传统 $`\xi_1\asymp L`$，$`\xi_2=\sqrt x/L^2`$。普通 Brun–Titchmarsh 直接给 $`O(x/(qL))`$，没有第二个对数。即便使用下一节更强的 FI 专用上界 $`O(x/(qL^2))`$，若扔掉幂条件，Mertens 定理给

```math
\frac{x}{L^2}\sum_{\xi_1<q\le \xi_2}\frac1q
   =\frac{x}{L^2}\big(\log\log \xi_2-\log\log \xi_1+o(1)\big)
   \asymp P(x)\lambda .
```

而只加到 $`x^{1/10}`$，(0.1) 就证明所余**事件次数和**的下界也有此量级。这不是并集下界。改用 (5.2)，主项和 $`\ll x/(L\xi_1\log\xi_1)`$，但至 $`\xi_2`$ 的误差上界仍为 $`O(x/L^2)`$。解决方法是把交界左移。固定

```math
B_0=L^6,\qquad Q_-=\sqrt{x}/L^6,\qquad Q_+=\sqrt{x}L^2 .
```

(5.2) 和素数计数上界给

```math
\sum_{B_0<q\le Q_-}\#\{p\le x:\mathcal B_q\}
   \ll_b x/(LB_0)+\sqrt x\,L\,Q_-/\log Q_-\ll_b x/L^6 . \tag{5.3}
```

在本文所需的两个下界尺度上都可忽略。区间 $`(\xi_1,B_0]`$ 由 式 (5.7) 处理，粗糙子族中根本没有它。

**第 IV 段。** $`q>Q_+`$ 且坏，则 $`p\mid b^m-1`$ 对某个 $`m=(p-1)/q\le x/Q_+`$。在 $`p>x/2`$ 上取不同素因子并取对数得

```math
\#\{p\in(x/2,x]:\exists q>Q_+,\ \mathcal B_q\}
 \le\frac{\sum_{m\le x/Q_+}\log\lvert b^m-1\rvert}{\log(x/2)}
 \ll_b (x/Q_+)^2/L \ll_b x/L^5. \tag{5.4}
```

若计到 $`x`$，仍可用 $`p>q>Q_+`$。一般截点 $`M_4=x/Q_+`$ 用此上界保证 $`o(x/L^2)`$ 需要 $`M_4=o(\sqrt{x}/\sqrt L)`$，保证 $`o(x/L^3)`$ 需要 $`M_4=o(\sqrt x/L)`$。这是估计的门槛，不能反推真实计数的必要条件。特别 $`Q_+=\sqrt x L`$ 对第二个目标没有严格余量。

#### 第 III 段，二维圆锥筛覆盖整个平方根窗口

逐个固定 $`\ell`$ 时，每个根类的长度约为 $`\sqrt x/q`$。在 $`q>\sqrt x`$ 时靠该长度的单变量筛确实失效。下述二维引理避免这一步。写 $`P^-(1)=\infty`$。

**引理。** 对奇素数 $`3\le q\le x^{3/5}`$、任意 $`c\not\equiv0\bmod q`$，一致有

```math
\#\{p\in I\cap\mathcal P_{\mathrm{FI}}:p\equiv c\bmod q\}
      \ll x/(qL^2),\qquad I=[1,x]\ \text{或}\ (x/2,x]. \tag{5.5}
```

若另要求 $`p\equiv1\bmod4,\ P^-((p-1)/4)>x^\delta`$，固定 $`\delta>0`$，则上界改为 $`\ll_\delta x/(qL^3)`$。

**证明。** 取 $`1\le u,v\le H_0=\lfloor\sqrt x\rfloor`$，$`N=u^2+v^2`$，$`u`$ 承担素坐标。所有所需表示均在此盒内。记 $`\mathcal C=\{(u,v)\bmod q:N=c\}`$。其未归一化 Fourier 系数在零处为 $`q-\chi_4(q)`$，在非零 $`(h,k)`$ 处为

```math
\frac1q\sum_{\alpha\ne0}e_q(-\alpha c)
     \sum_{u,v\bmod q}e_q(\alpha(u^2+v^2)+hu+kv)
  =\chi_4(q)\sum_{\alpha\ne0}e_q(-\alpha c-(h^2+k^2)/(4\alpha)).
```

这是配方及二次 Gauss 和平方公式，$`e_q(t)=e^{2\pi it/q}`$。由 [Weil 的 Kloosterman 和界](https://www.renyi.hu/~gharcos/weil.pdf) 其模至多 $`2\sqrt q`$，当 $`h^2+k^2=0`$ 时模为 1。

取平方自由奇数 $`d\le x^{1/100}`$，要求 $`(d,q)=1`$，指定 $`(u,v)\bmod d`$ 的一个类。两坐标分别是一段公差为 $`d`$ 的等差数列，长度 $`M_i=H_0/d+O(1)`$。模 $`q`$ 的 Fourier 绝对值和至多 $`M_i+O(q\log q)`$，因为非零频由几何级数和 $`d`$ 可逆性控制。除去联合零频后，对两个变换取乘积，由反演得该类中的圆锥点数为

```math
\frac{q-\chi_4(q)}{q^2}\frac{H_0^2}{d^2}
   + O\left((\sqrt q+H_0/(d\sqrt q))L^2\right). \tag{5.6}
```

这里零频长度取整的 $`O((1+H_0/d)/q)`$ 已吸收。用完整的非零频和时必须先减去 $`M_1M_2`$。

对 $`r\ge5,\ r\ne q`$ 筛 $`uN`$，或另筛 $`N-1`$。设 $`\rho_j(r)`$ 为相应零点并集大小，$`j=2,3`$。有 $`r`$ 个 $`u=0`$ 点，$`r+(r-1)\chi_4(r)`$ 个 $`N=0`$ 点，二者交于原点。$`N=1`$ 有 $`r-\chi_4(r)`$ 个点，与 $`u=0`$ 交于两点。因此

```math
\rho_2(r)=2r-1+(r-1)\chi_4(r),\qquad
 \rho_3(r)=\rho_2(r)+r-\chi_4(r)-2 .
```

$`0\le\rho_j(r)<r^2`$，CRT 给 $`\rho_j(d)\le 4^{\omega(d)}d`$。由模 4 素数定理和 Mertens 公式，$`h(r)=\rho_j(r)/r^2=(j+\chi_4(r))/r+O(r^{-2})`$ 满足维数 $`j`$ 的乘积条件，$`V(z)\asymp(\log z)^{-j}`$。跳过单个 $`q`$ 至多改变一个一致有界的因子。

取筛水平 $`D=x^{1/100}`$，筛限 $`z=x^\epsilon`$，其中 $`0<\epsilon<\min(1/100,\delta)`$ 足够小以用基本引理，第一种情形无 $`\delta`$ 限制。所有 $`d\le D`$ 的 (5.6) 误差乘上 $`\rho_j(d)`$ 和固定次除数权后合计

```math
\ll x^{o(1)}\big(D^2\sqrt q+D H_0/\sqrt q\big)=o\big(x/(qL^3)\big)
```

一致成立，最右端两个相对幂分别至多 $`x^{-0.08+o(1)},x^{-0.19+o(1)}`$。若 $`u\le z`$ 是被误删的素数，直接按 $`u`$ 固定，$`v`$ 至多有两个根类，漏项 $`O(z(1+H_0/q))`$ 也在余量内。若 $`p=N\le z`$，则 $`u\le z`$，已包含在所补的漏项中。附加粗糙条件保证奇筛素数不整除 $`N-1`$。于是上界为 $`\ll H_0^2/(qL^j)`$，证毕。

由分部求和及 $`\pi(t)\ll t/\log t`$，

```math
\sum_{Q_-<q\le Q_+}1/q\ll (1+\log(Q_+/Q_-))/L\ll\lambda/L .
```

故整个扩大的第 III 段只用 $`p\equiv1\bmod q`$ 就损失 $`O(x\lambda/L^3)`$，粗糙子族只损失 $`O_\delta(x\lambda/L^4)`$。全区间版本还用于第 6.5 节。

#### 合并及大阶

**合并五段。** (5.3)–(5.7) 推出

```math
\limsup_{x\to\infty}
 \frac{\#\{p\in\mathcal P_{\mathrm{FI}}\cap(x/2,x]:\exists q>B,\ q\mid i_p(b)\}}
      {P_{(x/2,x]}}\ll_b 1/B. \tag{5.9}
```

与本节开头的预筛下界比较。这里的常数与 $`B`$ 无关。该子集没有 $`q\le B`$ 的坏事件。先取 $`B`$ 充分大使 (5.9) 上界小于此下界的一半，再令 $`x`$ 充分大，即得推论 1 的原根下界。这个论证给出正的相对下密度，没给出 Artin 常数。若 $`\lvert b\rvert`$ 是平方，则前述二次障碍给出反向分类。

**单底数的大阶。** 对任意固定 $`\lvert b\rvert>1`$，包括完全幂，(5.9) 仍成立。给定 $`\epsilon>0`$，先取 $`B`$ 使大素因子坏事件上极限小于 $`\epsilon/2`$。再对每个 $`q\le B`$ 取固定大 $`j`$，由 $`i_p(b)\mid p-1`$、(0.1)–(0.3)，$`\sum_{q\le B}\mathbb P(q^j\mid p-1)`$ 的极限小于 $`\epsilon/2`$。其余情形 $`i_p(b)\le\prod_{q\le B}q^{j-1}`$。故指标在 FI 样本中依概率有界，对任意 $`\psi(t)\to\infty`$，

```math
\operatorname{ord}_p b>(p-1)/\psi(p)
       \quad\text{对相对密度一的 FI 素数成立}. \tag{5.10}
```

从倍增块到全区间，先保留末尾固定多个块，余下质量由 $`P(x)\sim Cx/L^2`$ 任意压小。特别任意固定 $`0<\delta<1/2`$ 的 $`p^{1/2+\delta}`$ 都可超过。底数 $`0,\pm1`$ 不在此断言内。

#### 粗糙子族

令 $`p\equiv c\bmod8M,\ c\equiv5\bmod8,\ (c(c-1),M)=1`$，$`M`$ 为固定奇数。对 $`n=(p-1)/4`$，奇素数 $`q\nmid M`$ 的整除密度为 $`G(q,1)`$。故以 $`X_0=P_I G(8M,c)`$，$`2\delta<\theta<1/8,\ z=x^\delta`$ 有

```math
\#\{p\in I\cap\mathcal P_{\mathrm{FI}}:p\equiv c\bmod8M,\ P^-(n)>z\}
 \ge X_0 V(z)(f(\theta/\delta)+o(1))\gg x/L^3.\tag{5.12}
```

取 $`M=1,b=2`$。二次坏事件由模 8 排除，奇坏因子必大于 $`x^\delta`$。由 (5.3)–(5.5)，损失 $`O_\delta(x/L^6+x/L^5+x\lambda/L^4)=o(x/L^3)`$。同样取 $`\delta=1/57`$ 作用于第 6.2 节的平方自由 $`P_6`$ 子族，其最小素因子至少 $`x^{1/56}`$，故其中以 2 为原根的比例趋一。

#### 为何精确密度还差一个联合分布

**精确缺项。** 对固定 $`B`$ 作容斥要数 FI 素数在各 $`K_d=\mathbb Q(\zeta_d,b^{1/d})`$ 中的完全分裂，其中 $`d\mid\prod_{q\le B}q`$。对平方自由 $`d`$，该域等于相关 $`K_q`$ 的合成域，由 Bézout 组合 $`d/q`$ 可见。例如对 $`b=2`$，即使 $`B=3`$，非阿贝尔部分也没有 (0.1) 那样的主项输入。上文已给出一致尾估计，故若每个固定 $`d`$ 的交集密度存在，先固定 $`B`$ 再令 $`B\to\infty`$ 就可得真正的 Artin 密度。不需先证明一直到 $`\sqrt x`$ 的 FI 扭曲渐近式。

对奇平方自由 $`r`$ 置 $`K_r=\mathbb Q(\zeta_r,b^{1/r}),\ U_r={\mathrm{Gal}}(K_r/\mathbb Q(\zeta_r))`$。

进一步，令 $`e_b=\gcd_{l\mid \lvert b\rvert,\ l\ {\mathrm{prime}}}\nu_l(\lvert b\rvert)`$。则
$`d_r=\lvert U_r\rvert=r/(r,e_b)`$。事实上对每个 $`q\mid r`$，若 $`q\mid e_b`$ 则没有额外扩张，否则 $`K_q`$ 非阿贝尔，不能包含在圆分域，故在 $`\mathbb Q(\zeta_r)`$ 上加 $`q`$ 次根的次数为 $`q`$。各次数两两互素且各扩张 Galois，合成即得公式。记 $`W_r`$ 为在模 $`[M,r]`$ 的 FI 局部概率下，同时满足 $`p\equiv1\bmod r`$ 与 $`(b/p)=-1`$ 的质量，$`M`$ 如上面的二次部分。**若另证**对每个固定 $`r`$，这两个限制内且在 $`K_r`$ 分裂的 FI 素数占全部 FI 素数的比例趋于 $`W_r/d_r`$，则相对原根密度为

```math
\sum_{r\ {\mathrm{odd},\ sf}}\mu(r)\frac{W_r}{d_r}.
```

证明是先对有限个奇素数容斥，再用 (5.9) 截尾。该级数由 $`W_r\le G(r,1),\ d_r\ge r/e_b`$ 绝对收敛。这里的额外假设涉及非阿贝尔纤维的平均，超出了 (0.1) 的内容。

#### 一个保留全部小模算术级数统计的反模型

为严格区分“缺一种证明”和“边际信息本身不决定交集”，这里给出两个**素数子集**模型。它们有 (0.1) 的全体单位类主项，甚至可按 $`U(x)`$ 归一化，却在 $`K_3=\mathbb Q(\zeta_3,\sqrt[3]2)`$ 上给不同答案。模型不声称保留坐标素性。

取 $`T`$ 的倍增块 $`(T,2T]`$，$`D=T^\epsilon`$，其中 $`\epsilon>0`$ 是充分小的常数。对奇素数 $`r`$ 置 $`a_r=(r-1-\chi_4(r))^{-1}`$，对符号 $`z=\pm1`$ 写

```math
(1-a_r z)^{1/2}=A_r(1+c_r z),\qquad
 A_r=1+O(r^{-2}),\quad \lvert c_r\rvert=(2r)^{-1}+O(r^{-2}).
```

取 $`Q=(2T)^{1/8}`$，对奇平方自由 $`d`$ 写 $`c_d=\prod_{r\mid d}c_r`$，$`\chi_d(p)=(p/d)`$。在 $`p\equiv1\bmod4`$ 的素数上使用非负权

```math
W(p)=\left(\prod_{2<r\le Q} A_r\right)^2
 \left(\sum_{\substack{d\le D,\ d\ {\mathrm{odd}\ squarefree}\\P^+(d)\le Q}}
                    c_d\chi_d(p)\right)^2.
```

这里 1 的空积为 1。Mertens 给 $`\sum_{d\le D}\lvert c_d\rvert\ll\sqrt{\log(2D)}`$，故 $`W\ll\log(2D)`$。

先在各奇素数处独立取均匀单位，并固定模 $`m\le Q`$ 的一个相容单位类。对 $`r\mid m`$ 符号已定，其余为独立公平符号。去掉 $`d\le D`$ 的限制，平方后的条件期望恰为 $`\prod_{r\mid m,\ r>2}(1-a_r(c/r))`$，这里 $`c`$ 是给定类。截断误差有幂节省。事实上令 $`R=\prod_{r\mid m,r>2}r,\ 0<\beta<1/2`$，按 $`d=uv,\ u\mid R,\ (v,R)=1`$ 分解，正交性及三角不等式给截去部分的 $`L^2`$ 范数上界

```math
\ll D^{-\beta}\prod_{r\mid R}(1+\lvert c_r\rvert r^\beta)
                    \left(\prod_{r\le Q,\ r>2}(1+c_r^2r^{2\beta})\right)^{1/2}
 \ll D^{-\beta}T^{o(1)}.
```

第一乘积是 $`T^{o(1)}`$，因为每个因子最终小于 $`r^\delta`$ 对任意 $`\delta>0`$ 成立，第二乘积一致有界。不截断的范数同样为 $`T^{o(1)}`$。再用 Cauchy–Schwarz 即得平方期望误差。二进部分在 $`p\equiv1\bmod4`$ 下按单位均匀。乘上该条件下原来落入所给类的概率，所得正是 $`G(m,c)`$，误差 $`\ll D^{-\beta}T^{o(1)}/\varphi(m)`$。

现在分别乘上 $`S_3`$ 类函数 $`J_+,J_-`$，在恒等元、非平凡三循环、对换上取值依次为 $`(3,0,1)`$ 与 $`(0,3/2,1)`$。在每种符号条件下二者均值都为 1。任意圆分域与 $`K_3`$ 的交包含于 $`\mathbb Q(\zeta_3)`$，故按一个圆分类条件平均后这两个权均不改变上述计算。将独立模型转为素数求和的误差可明确控制。展开平方，对每对 $`d_1,d_2`$ 用 $`K_3\mathbb Q(\zeta_l)`$，$`l=[4,m,d_1,d_2]\le4mD^2`$。次数 $`O(l)`$，对数判别式 $`O(l\log(2l))`$，后者由圆分判别式及固定域合成界给出。固定模 $`m`$ 的一个类至多提升到 $`4D^2`$ 个模 $`l`$ 的类，每类至多六个群元素。由有效 Chebotarev（见上文），每个共轭类误差 $`\ll T^{1/2} l\log^2 T`$，对子区间一致。因此**全部** $`m\le Q`$ 的最大误差和

```math
\ll T^{1/2}Q^2D^4\log^{O(1)}T=o(T^{1-\delta_0})
```

对某个 $`\delta_0>0`$ 成立。模型截断误差求和也有幂节省，用 $`\sum_{m\le Q}1/\varphi(m)\ll\log Q`$。同样可以在 $`J_\pm`$ 上再乘恒等元指示函数。

最后以概率 $`2U'(p)\log p\,W(p)J_\pm({\mathrm{Frob}}_p)`$ 独立选取这些素数，其余不取。由极坐标

```math
U'(t)\log t=\frac{\Psi(1)}4\int_{-\arccos(2/\sqrt t)}^{\arccos(2/\sqrt t)}
                  \frac{d\alpha}{\log(\sqrt t\cos\alpha)}\ll 1/\log t .
```

在一块上的总变差也有此界，将进入积分区间的新角度部分和原有角度上单调递减的部分分开即可（新角度长度 $`O(T^{-1/2})`$）。因 $`W\ll1+\epsilon\log T`$，选足够小的固定 $`\epsilon`$ 即为合法概率。部分求和得到 $`U`$ 的增量作主尺度，其中 2 抵消 $`1\bmod4`$ 的密度。Hoeffding 不等式及联合界保证存在选择，使块内所有整数端点、模数、剩余类及分裂子计数偏差均 $`\le T^{2/3}`$，因为事件数为 $`T^{O(1)}`$。这仍给总和幂节省。逐块选择即可得到全局模型。对任一固定 $`\theta<1/8`$，取 $`8\theta<b_0<1`$，$`T\ge x^{b_0}`$ 用上述估计，更早各块合起来对 $`m\le x^\theta`$ 由整数计数及主项界只损失 $`O((x^{b_0}+x^\theta)L^{O(1)})`$。

两个模型因此具有同一无权 BV 数据。在 $`p\equiv1\bmod3`$ 内，第一种全分裂，第二种全不分裂，故整体分裂比例分别为 $`G(3,1)=1/3`$ 和 0（有限例外无关）。这给出了阿贝尔 BV 加普通 Chebotarev **边际**的反例。要断言真实 FI 的精确比例，还须用到坐标素性与分裂的联合信息。

#### 只给 BV 和子群估计时的 85 个候选

**子群引理。** 设 $`a_1,\ldots,a_k\in\mathbb Q^\times`$ 乘法独立，略去分子、分母的素因子，$`Y\ge1`$。记 $`\Gamma_p=\langle a_1,\ldots,a_k\rangle\bmod p`$。则

```math
\sum_{\lvert\Gamma_p\rvert\le Y}\log p\ll_{\bf a}Y^{1+1/k},\qquad
 \#\{p\in(x/2,x]:\lvert\Gamma_p\rvert\le Y\}\ll_{\bf a}Y^{1+1/k}/L. \tag{5.13}
```

**证明。** 取 $`H=\lfloor Y^{1/k}\rfloor`$。$`\{0,\ldots,H\}^k`$ 有多于 $`Y`$ 个指数向量。映到 $`\Gamma_p`$ 后必有碰撞，故某个 $`0\ne e\in[-H,H]^k`$ 满足 $`\prod_i a_i^{e_i}\equiv1\bmod p`$。写这个有理数为最简 $`U_e/V_e`$。独立性给 $`U_e-V_e\ne0`$，且 $`\log\lvert U_e-V_e\rvert\ll_{\bf a} H`$。每个所求 $`p`$ 都整除 $`\prod_{0<\lVert e\rVert_\infty\le H}\lvert U_e-V_e\rvert`$，对数至多 $`O_{\bf a}(H^{k+1})`$。除以 $`\log(x/2)`$ 得第二式。证毕。

若 $`1/17<\delta<1/16`$，粗数最多有 16 个素因子。若一个因子 $`q`$ 对 16 个独立底数同时为坏，它们生成的群至多 $`x^{1-\delta}`$，而 $`(1-\delta)(1+1/16)<1`$，故可忽略。取 241 个不同素数底数，全部预筛成非平方剩余（模 8 取 5，奇底数处取非剩余，均异于 1），每因子最多排除 15 个，$`241>16\cdot15`$。以下给出更小的充分数。

为使不同水平的数字可复算，令水平上确界 $`\Theta=1/N`$，这里 $`N\in\{12,8,6,5,4\}`$。写 $`z=x^{1/v}`$，$`2N<v\le4N`$，$`s=v/N`$。先写 $`\theta\uparrow1/N`$ 的极限主系数，使用时保留严格正差。只计 $`P^-(n)>z`$ 的 $`n`$。对有界非负、分段连续、支撑在 $`[1/v,b_1]`$ 的权 $`w(t)`$，$`b_1<1/N`$，记 $`t_q=\log q/L`$，$`W(n)=\sum_{q\mid n}w(t_q)`$。则在此粗糙族中

```math
\frac{\sum W(n)}{\#\{n\}}
 \ \le\ \frac{1}{\log(s-1)}
        \int_{1/v}^{b_1}\frac{w(t)}{t(1-Nt)}\,dt+o(1) \tag{5.15}
```

按“极限上界”理解，即任意大于右侧积分系数的数，在取足够近的固定内部水平后，均为所有充分大 $`x`$ 的上界。证明如下。分母用 (5.12)，分子逐 $`q`$ 对 $`q\mid n`$ 的序列用水平 $`x^\theta/q`$ 的上界筛，主项为 $`X_0 h(q)V(z)(F(v(\theta-t_q))+o(1))`$。因 $`q>z`$，局部筛积未变。模数 $`qd`$ 的重数至多 $`\tau(qd)`$，故总误差可用 (0.1)。由 $`\sum h(q)`$ 的 Mertens 分部求和和 (0.4)，得到上式。这里 $`0<v(\theta-t_q)\le3`$ 且与 0 有固定距离。若平均上界严格小于 $`H`$，Markov 给 $`W(n)<H`$ 的正比例。粗糙族中非平方自由的 $`O(x/z)`$ 个样本随后删除。

例如取一致罚权 $`(1-ut)_+`$，平均后加 $`u`$ 就控制不同因子数。更有效的做法是逐因子按大小计费。

#### 按每个因子大小计费

**离散安全余量。** 取整数 $`2N<V\le4N,\ k=V-1`$，固定充分小的 $`\rho>0`$，取 $`1/v=1/V+2\rho`$。对 $`t>1/v`$，令

```math
m_\rho(t)=\min\{m\ge0:t>1/(m+2)+\rho\}\le V-2.
```

若某个 $`q\mid n`$ 对至少 $`m+1`$ 个乘法独立的候选都是坏因子，且 $`m=m_\rho(t_q)`$，这 $`m+1`$ 个候选生成的子群有大小至多 $`x^{1-1/(m+2)-\rho}`$。由 (5.13)，这样的素数数目 $`\ll x^{1-\rho(1+1/(m+1))}/L`$。只对有限多个 $`m`$ 和候选子集取并，**不再乘可能的 $`q`$ 的个数**。对素数候选取前 $`S`$ 个素数，全部规定为非平方剩余。对一般整数候选用下述 $`k`$ 个生成元和前 $`S`$ 条 Vandermonde 向量。任意至多 $`k`$ 个向量在 $`\mathbb Q`$ 上独立，故对应底数乘法独立。于是除 $`o(x/L^3)`$ 例外，所有候选中至多

```math
\sum_{q\mid n}m_\rho(t_q) \tag{5.18}
```

个失败。临界点两侧不能只用没有固定余量的 $`\lfloor1/t_q\rfloor`$。

**直接筛 (5.18)。** 固定 $`A>N(N-1)`$，取 $`w(t)=(m_\rho(t)-At)_+`$。由 $`\sum_{q\mid n}t_q\le1`$，(5.18) 至多 $`A+W(n)`$。充分小的 $`\rho`$ 使权的右端与 $`1/N`$ 有严格距离，因为其极限至多 $`\max(1/(N+1),(N-1)/A)<1/N`$。令 $`\rho\downarrow0`$，在 $`(1/(m+2),1/(m+1))`$ 上极限计费为 $`m`$。由 (5.15) 和有界收敛，若整数 $`S`$ 满足

```math
\boxed{\quad S> B_N(V,A)= A+
 \frac{\displaystyle\sum_{m=N-1}^{V-2}
  \left[m\log(b_m/a_m)+(m-A/N)\log\frac{1-Na_m}{1-Nb_m}\right]}
      {\log(V/N-1)}\quad} \tag{5.19}
```

即可。此处 $`a_m=1/(m+2),\ b_m=\min(1/(m+1),m/A)`$，略去 $`b_m\le a_m`$ 的项。式中方括号是 $`\int_{a_m}^{b_m}(m-At)/(t(1-Nt))\,dt`$。$`m<N-1`$ 时 $`m(m+2)<A`$，无贡献。使用时先固定小 $`\rho`$，再固定足够接近 $`1/N`$ 的内部水平，最后令 $`x\to\infty`$。由正的严格余量，(5.18) 小于 $`S`$ 的样本仍有 $`\gg x/L^3`$ 个。若其不同因子数为 $`t`$，则
$`\sum_{q\mid n}1/(m_\rho(t_q)+2)<1`$，故由 Cauchy–Schwarz，$`t^2< S-1+2t`$。

代入 $`N=8,V=28,A=56.1`$，得 $`84.7600<B_8(28,56.1)<84.7601`$。因此 85 个不同素数足够。若允许整数底数，取 $`a_1=2`$，其余为从 5 起连续的 26 个素数，预筛使第一个为非平方，其余为非 1 的平方。取 $`2\prod_{j=2}^{27}a_j^{m^{j-1}}`$，$`1\le m\le85`$。任意 27 行的 Vandermonde 行列式非零，且各底数均为非平方剩余。

**取整证书。** 以上 $`A`$ 按十进制有理数处理。下列短算法给出 (5.19) 的可重算区间，避免把浮点近似当作正性证明。每次算 $`\log t`$ 写 $`t=2^b y,\ 1\le y<2`$，用

```math
D(y)=2\sum_{j=0}^{21}\frac{((y-1)/(y+1))^{2j+1}}{2j+1},\qquad
 \log t=bD(2)+D(y)+E,\quad
 \lvert E\rvert\le (\lvert b\rvert+1)\frac{2\,3^{-45}}{45(1-1/9)}.
```

由反双曲正切级数的几何尾可得误差。此处 $`\lvert b\rvert<50`$，分母 $`\log(5/2)>0.9`$，全部系数绝对值之和小于 $`10^4`$。用上述有理多项式替换对数，乘 $`10^6`$ 后向下取整为 84760079，未放大时误差小于 $`10^{-11}`$。

### 6.2　移位、逐个偶数和商列的六殆素数

以下 $`\Theta=1/8`$ 为全模数水平的上确界。本小节与第 6.3、6.4 节共用筛法公式 (0.1) 至 (3.14)，局部记 $`g(d;c)=G(d,c)`$。先把正象限、右半平面计数和双对数权逐一对齐。$`M_{\mathbb H}`$ 只带坐标权，$`W_{\mathbb H}`$ 带两层权，两者不可混用。

记 $`B_d(c)=S_d(c)`$，$`\gamma_E`$ 是 Euler 常数。

设 $`W_{\mathbb H},W_{\mathrm{Q}}`$ 分别在 $`m\in\mathbb Z,m>0`$ 对 $`\Lambda(\ell)\Lambda(n)`$ 求和，都限制 $`n\le x,\ n\equiv c\bmod d`$。精确地

```math
W_{\mathbb H}=2 W_{\mathrm{Q}}+
 \sum_{\ell\le\sqrt x,\ \ell^2\equiv c(d)}\Lambda(\ell)\Lambda(\ell^2).
 \tag{0.1}
```

轴项在双 $`\Lambda`$ 权下存在，至多 $`O(\sqrt x L^2)`$。外层是真素数时轴项为零。每个奇素数的两平方表示若存在，由 $`\mathbb Z[i]`$ 唯一分解，正坐标无序对唯一，一奇一偶。$`p=2=1^2+1^2`$ 不入集。两坐标皆素的充要条件是正坐标为 $`2`$ 和一个奇素数。若 $`U_{\mathbb H},U_{\mathrm{Q}}`$ 数的是两层都为素数的表示，有

```math
U_{\mathbb H}/2=U_{\mathrm{Q}}=\pi_F(x;d,c)
 +\#\{t\ {\mathrm{odd}\ prime}:4+t^2\le x,\ 4+t^2\ {\mathrm{prime}},\ 4+t^2\equiv c(d)\}.
 \tag{0.2}
```

只有 2 这个坐标为素数时，该素数只计一次。整个含 2 的族至多 $`O(\sqrt x)`$。特别地，**所有** FI 素数均为 $`1\bmod4`$。

以下 (T)、(0.3)、(0.4) 分别指加权定理 A、无权定理 A 和 $`\pi_F(x)=\pi_F^*(x)+O_J(xL^{-J})`$，其中 $`\pi_F^*(x)=U(x)\sim\kappa_0 x/L^2`$。$`M_{\mathbb H}(x;d,c)`$ 指右半平面只带 $`\Lambda(\ell)`$、外层为真素数的和。将第 0 节的局部公式简记为

```math
g(d;c)=\frac{B_d(c)}{\varphi(d)^2}\prod_{r\mid d}(1-\chi_4(r)/(r-1))^{-1},
 \quad g(r;c)=\frac1r+O(r^{-2}),\quad g(r^j;c)=r^{1-j}g(r;c).\tag{0.5--0.7}
```

后两式限奇素数和单位类。

#### 0.3　三个筛列

令 $`\mathcal A`$ 为下表的 $`n`$ 列，$`X_{\mathcal A}`$ 是**主项**。第一、二列可删 $`p\mid a`$ 或 $`p\mid N`$，余下 $`p\le x`$。$`x=N`$ 时 $`p=N`$ 不会出现。首列删 $`n\le0`$。三列中 $`p\mapsto n`$ 都是单射。

| $`n`$ | 限制 | $`X_{\mathcal A}`$ | 奇 $`r`$ 的局部密度 $`h(r)`$ |
|---|---|---:|---|
| $`p+a`$ | $`a\ne0`$ 偶 | $`\pi_F^*(x)`$ | $`g(r;-a)`$ 若 $`r\nmid a`$，否则 0 |
| $`N-p`$ | $`N=x`$ 偶 | $`\pi_F^*(x)`$ | $`g(r;N)`$ 若 $`r\nmid N`$，否则 0 |
| $`(p-1)/4`$ | $`p\equiv5\bmod8`$ | $`\pi_F^*(x)/2`$ | $`g(r;1)`$ |

三列均有 $`h(2)=0`$。$`p+2\equiv3\bmod4`$，$`N\equiv0,2\bmod4`$ 时 $`N-p`$ 依次为 $`3,1\bmod4`$，都允许普通素因子。第三列限制等价于 $`v_2(p-1)=2`$。奇 $`d\mid n`$ 等价于 $`p\equiv1(d)`$，连同模 8 条件是模 $`8d`$ 的一个单位类，质量 $`g(d;1)/2`$。若 $`r\mid N`$ 且 $`r\mid N-p`$ 则 $`p=r`$，删掉的至多 $`\omega(N)`$ 个，固定移位同理。即使不删，$`N>0`$ 时每个这样的 $`p`$ 对正值 $`n`$ 的除数误差总量也仅 $`x^{o(1)}`$。

对平方自由 $`d`$ 乘性延拓 $`h`$，置 $`R_d=\#\{n\in\mathcal A:d\mid n\}-X_{\mathcal A}h(d)`$。由 (0.3) 对本表任意 $`\eta<\Theta`$，

```math
\sum_{d\le x^\eta}\mu^2(d)\tau(d)^B \lvert R_d\rvert\ll_{J,B,\eta}xL^{-J}.
 \tag{0.8}
```

先取稍大指数吸收 8，逐模删项至多 $`O_a(1+\log x)`$。$`\max_c`$ 在模和内给出对 $`N`$ 的一致性。加权版由 Cauchy–Schwarz、无权任意对数节省及 $`\lvert R_d\rvert\ll (x/d)\tau(d)^C`$ 和 $`\sum_{d\le x}\tau(d)^k/d\ll_k L^{2^k}`$ 得到。

写

```math
V_h(z)=\prod_{r<z}(1-h(r)),\qquad
 \mathfrak S(h)=\prod_r\frac{1-h(r)}{1-1/r}
 =2\prod_{\substack{r>2\\r\mid A}}\frac r{r-1}
     \prod_{\substack{r>2\\r\nmid A}}\frac{1-g(r;c)}{1-1/r},
 \tag{0.9}
```

其中 $`(A,c)=(a,-a),(N,N),(1,1)`$ 依次定义 $`\mathfrak S_{\mathrm{FI}}(a),\mathfrak S_{\mathrm{FI}}^{\mathrm{Gold}}(N),\mathfrak S_{/4}`$。前两列的 $`V_h`$ 就是略去 $`r\mid A`$ 的乘积。第三列的因子 2 和 $`X_{\mathcal A}`$ 的半数需要同时保留。奇素数为 3 时，平方、非平方类依次给 $`1/3,2/3`$。为 5 时给 $`1/6,1/3`$。$`r\ge7`$ 时分子介于 $`r-3`$ 和 $`r+1`$，分母至少 $`(r-1)(r-2)>r+1`$。有限删因子只增大乘积。其余因子统一为 $`1+O(r^{-2})`$，故三种级数均正且有统一正下界。

对每个固定 $`Z>0`$，Mertens 定理给出

```math
V_h(x^Z)=(1+o(1))\,\frac{e^{-\gamma_E}\mathfrak S(h)}{ZL},\qquad
 \prod_{w\le r<z}(1-h(r))^{-1}
 \le(1+O(1/\log w))\frac{\log z}{\log w}.
 \tag{0.10}
```

一致性来自 $`\sum_{r\mid N,\ r\ge x^Z}1/r\le 1/(Zx^Z)`$，及区间上去掉素数只减小逆积。对固定 $`A`$ 维数恰为 1。移动 $`N`$ 下所用的是一致的一维上条件和幂尺度的 (0.10)，没有假设任意小区间都有一致的双侧 Mertens 等式。

#### 1.1　线性筛的规格与直接答案

使用 Jurkat–Richert / Rosser–Iwaniec 线性筛，参看 [Matomäki–Zuniga-Alterman, Definition 2.4、Lemma 2.5、§4](https://arxiv.org/pdf/2405.19063#page=5) 及 Friedlander–Iwaniec, *Opera de Cribro*, (12.12)–(12.13)。所需形式为，若 (0.10) 的逆积上界成立，$`s=\log D/\log z>0`$ 固定，则

```math
(f(s)+o(1))X_{\mathcal A}V_h(z)-E_D
 \ \le S(\mathcal A,z)\le\
 (F(s)+o(1))X_{\mathcal A}V_h(z)+E_D,
 \qquad E_D\ll\sum_{d\le D}\mu^2(d)\tau(d)^{O(1)}\lvert R_d\rvert.
 \tag{1.1}
```

$`S`$ 表示无素因子 $`<z`$ 的项数，允许非负权。$`s<1`$ 的上界可把筛限降低到 $`D^{1/2}`$，在本处幂尺度用 (0.10)。记 $`K=2e^{\gamma_E}, J(s)=sF(s)/K,\ j(s)=sf(s)/K`$，此次规范化下

```math
J=1\ (0\le s\le3),\quad j=0\ (0\le s\le2),\quad
 J'(s)=j(s-1)/(s-1)\ (s>3),\quad
 j'(s)=J(s-1)/(s-1)\ (s>2).
 \tag{1.2}
```

由递推知 $`j(s)=\log(s-1)`$ 在 $`2\le s\le4`$ 成立，且 $`J`$ 非降。取 $`M=1/\Theta=8,\ D=x^\eta,\ \eta<\Theta,\ z=D^{1/v}`$。裸筛需 $`v>2`$，且 $`v/\eta<r+1`$ 才能仅由 $`n\ll x`$ 排除 $`r+1`$ 个因子。故最小 $`r=16`$。固定内部水平后再让 $`v\uparrow2+1/M,\eta\uparrow\Theta`$，保持上述严格性，得到以 $`\mathfrak S(h)X_{\mathcal A}/L`$ 为单位的下极限至少 $`2M\log(1+1/M)`$。

#### 1.2　Richert 对数权的精确泛函

令 $`y=D^{1/u},\ 1<u<v,\ v>2,\ m_D=1/\eta`$。对 $`z`$-粗数使用

```math
W(n)=1-\frac1\lambda\sum_{\substack{r\mid n\\z\le r<y}}
               \left(1-\frac{\log r}{\log y}\right),
 \qquad 0<\lambda<r_0+1-m_Du .
 \tag{1.3}
```

这里 $`r_0`$ 是目标因子数。去掉 $`r\ge z,\ r^2\mid n`$ 的所有项，其数至多
$`\sum_{z\le r\le\sqrt{Cx}}(Cx/r^2+1)\ll x/z+\sqrt x`$，由单射即可。其正贡献每项至多 1，负贡献无需补偿。余项罚和至少 $`\Omega(n)-\log n/\log y`$，因为大于等于 $`y`$ 的每个因子本应给非正项。故 $`W>0`$ 蕴含 $`\Omega(n)\le r_0`$。也可按重数直接写罚和再用同一估计和 $`\Omega(n)\ll 1/Z`$（$`z=x^Z`$）还原。等号 $`n=y^k`$ 不影响这一论证。

对主项用下筛，对 $`r\mid n`$ 的项用 $`D/r`$ 上筛。$`r\ge z`$ 保证和小筛因子互素，合并误差时 $`rd`$ 的分解数由除数权吸收。由 (0.8)、(0.10) 和 $`\sum_{x^b\le r<x^c}h(r)=\log(c/b)+o(1)`$（$`0<b<c`$ 固定，$`r\mid N`$ 的删项一致可忽略），令 $`\lambda\uparrow r_0+1-m_Du`$ 得

```math
\liminf\frac{\#P_{r_0}}{\mathfrak S(h)X_{\mathcal A}/L}
 \ \ge\ 2M\left[j(v)-\frac{I(u,v)}{r_0+1-Mu}\right],
 \qquad
 I=\int_1^{v/u}(1-ut/v)\frac{v J(v-t)}{t(v-t)}\,dt .
 \tag{1.4}
```

右边先固定参数再令 $`\eta\uparrow\Theta`$。$`t=\log r/\log z`$。筛函数可按有限小区间取上下包络再令网格变细。若 $`r_0+1-Mu\le0`$ 参数不可用。取最大允许的 $`\lambda`$ 优化了计数下界。以 $`x`$ 为底的传统参数为 $`u/\eta,v/\eta`$。在固定 $`z,y`$ 下提高 $`D`$ 只增大下筛、减小上筛，故考察端点足够。

设 $`l=v(1-1/u)`$，并置

```math
A(v)=\int_0^{v-1}\frac{J(h)}{v-h}\,dh
 =\log v+\int_3^{v-1}J'(h)\log(v-h)\,dh ,
 \tag{1.5}
```

其中空区间积分取零。则

```math
I=\int_l^{v-1}\left(\frac1{v-h}-\frac{u-1}h\right)J(h)\,dh,\qquad
 I_u=-\int_l^{v-1}J(h)\,\frac{dh}{h}.
```

边界项恰好为零。$`I`$ 严格凸，$`I_u`$ 从 $`-\infty`$ 到 0。正性门槛需要最小化 $`Mu+I/j-1`$。由 $`\int_1^{v-1}J(h)\,dh/h=j(v)`$，唯一极小点是

```math
l=e^{-(M-1)j(v)}<1,\quad u=v/(v-l),\quad
 B(v)=A(v)+\log(1-l/v),\qquad
 r_0>M+\delta_M(v),\quad \delta_M(v)=B(v)/j(v)-1 .
 \tag{1.6}
```

对整个 $`v>2`$ 都有 $`\delta_M(v)>0`$。确实

```math
A-j=\log\frac v{v-1}+
 \int_1^{v-1}\left(\frac1{v-h}-\frac1h\right)J(h)\,dh
 \ \ge\ \log\frac v{v-1}
```

由 $`h\leftrightarrow v-h`$ 配对及 $`J`$ 非降。又 $`l<1`$。取 $`v=4`$ 已有 $`\delta_M<\log4/\log3-1<1`$。这无须任何数值近似就严格确定了最小整数 $`r_0=M+1`$。

#### 1.4　Greaves 判据

Greaves 的《Sieves in Number Theory》第 5 章命题 1 的充分数值版对 $`R\ge5`$ 取 $`n<D^\rho,\ \rho<R-0.124821`$。取 $`\eta=3/25,\rho=8.4`$ 即得 $`R=9`$，而 $`R=8`$ 时上限为 7.875179。若需移动 $`N`$ 的双侧维数条件，先在 $`w=L^B`$ 用水平 $`x^\epsilon`$ 的基本引理预筛，余下 $`r\mid N`$ 的倒数和为 $`O(L^{1-B})`$。对每个 $`d\le D/x^\epsilon`$ 展开预筛，主项相对误差可任意省对数，余项由 (0.8) 吸收。再取足够小的固定 $`\epsilon`$。粗数中的大平方仍按上段删去。

#### 1.4a　为什么只看整除余项确实不能降到 $`P_M`$

这里给一个 Selberg 型反例，补上“判据不够”和“数据本身不够”的区别。思路是把一维奇偶反例乘上 $`M-1`$ 个在筛水平以外的素数。背景见 [Greaves 对 Selberg 例和加权筛次数的说明，§2](https://bibliotheque.imo.universite-paris-saclay.fr/media/filer_public/d0/32/d0326eb6-71ce-4e3c-afbf-4f2d310230ef/journees-de-theorie-analytique-et-elementaire-des-nombres_1980.pdf#page=49)。以下构造直接适配 (0.6)，允许移动删因子，且可用不同整数实现。

在本节三个筛列的任一列取相同的 $`h`$，包括 $`h(2)=0`$。令

```math
w(r)=\frac{(r-1)h(r)}{1-h(r)},\quad
 a(s)=\prod_{r\mid s}w(r),\quad
 C_h=\prod_r(1+(w(r)-1)/r),\quad
 H(d)=\prod_{r^k\parallel d}r^{1-k}h(r).
```

本小节的 $`H`$ 是整除密度。未删除处 $`w(r)=1+O(1/r)`$，删去处为 0，故 $`C_h^{\pm1},a(s)\ll(\log(3L))^{O(1)}`$ 对 $`s\le x`$ 一致。记 $`\lambda_L(s)=(-1)^{\Omega(s)}`$，$`Y=x^{1/M-1/\log L}`$。对每个固定 $`\eta<1/M,\ d\le x^\eta`$，有

```math
\sum_{\substack{Y/2<s\le Y\\d\mid s}}a(s)(1+\lambda_L(s))
   = (Y/2) C_h H(d)+O\big(x^{o(1)}(Y/d)^{3/4}\big).
 \tag{1.9a}
```

确实，抽出 $`s=dt`$ 之后，未扭曲和扭曲的 $`t`$ 级数分别为

```math
a(d)\zeta(z)\prod_{r\nmid d}(1+(w(r)-1)r^{-z}),\qquad
 \lambda_L(d)a(d)\frac{\zeta(2z)}{\zeta(z)}
       \prod_{r\nmid d}(1-(w(r)-1)r^{-z}).
```

在 $`\Re z\ge3/4`$ 上，两个修正积为 $`x^{o(1)}`$，因坏素数只多付 $`\exp(O(\sum_{r\mid 2A}r^{-3/4}))`$，用 $`L`$ 两侧分估即可。绝对系数按 $`t^{-3/4}`$ 加权亦如此。与 $`1`$ 及 $`\lambda_L`$ 分别卷积，用 $`\sum_{n\le u}\lambda_L(n)\ll u^{3/4}`$ 即得 (1.9a)。后一界由 Dirichlet GRH 对 $`\zeta(2z)/\zeta(z)`$ 在 $`2/3`$ 线上作截断 Perron 得到，倒函数的小幂界可用第 2.4 节同一论证。主项恒等式用 $`w(r)/(1+(w(r)-1)/r)=rh(r)`$。没有在小素数处除以可能为零的复局部因子。

将每个 $`s`$ 以

```math
\left\lfloor \frac{2 X_{\mathcal A}}{Y C_h}a(s)(1+\lambda_L(s))\right\rfloor
```

个不同的 $`n=s q_1\cdots q_{M-1}`$ 代替。所有 $`q_i>Y`$ 互异，积在 $`[x/(8Y),x/(5Y)]`$。选择数确实足够。令 $`\xi=1/\log L,\ b=(1-\log Y/L)/(M-1)`$。对前 $`M-2`$ 个素数，在 $`[b-\xi/(4M),b+\xi/(4M)]`$ 内为它们的对数指数分配互不相交、长度 $`\gg_M\xi`$ 的区间。给定它们的积 $`Q`$，末个素数取于 $`[x/(8YQ),x/(5YQ)]`$，指数为 $`b+O(\xi/4)+O(1/L)>\log Y/L`$，可避开已用的素数，必要时指定一个奇的模 4 类以匹配 $`n`$ 的剩余类。由固定模素数定理和 Mertens，各 $`s`$ 可选积至少 $`\gg_M x\xi^{M-2}/(YL)`$ 个（除以至多 $`(M-1)!`$ 的重数），多于上式所需的 $`O(x(\log(3L))^C/(YL^2))`$。不同 $`s`$ 由去掉 $`>Y`$ 的素因子唯一恢复。

这些整数在 $`[x/16,x/5]`$ 内，满足相同大小界，大平方因子删除的单射估计也相同。每个保留的 $`s>1`$ 有偶数个素因子，故 $`\Omega(n)\ge M+1`$。但对每个固定内部水平，$`d\mid n`$ 等价于 $`d\mid s`$，(1.9a) 的总误差和取整损失至多

```math
x^{o(1)}X_{\mathcal A}(x^\eta/Y)^{1/4}
   +O(Yx^\eta)=O_J(xL^{-J}),
```

即使乘任意固定除数幂亦然。于是 (0.8) 甚至相应的素数幂数据、正确的奇偶类与大小信息都成立，仍无 $`P_M`$。这证明仅依这些输入的任意通用权，包括任意层次的整除线性组合，都不能越过表中的 $`M+1`$。这是针对这些输入的 **Type A** 反例。它没有给出真实 FI 表示或全模全类的 (T)，更没有满足下一节的联合射线类估计。

#### 1.5　额外分布与 Selberg 上筛引理

下面的额外输入直接由 Dedekind ERH 推出。它同时改进推论 1 和 2。为避免对一个实坐标和一个范数独立性的误用，先给出精确的联合计数。

**有限群计数。** 令 $`\mathcal O=\mathbb Z[i]`$，$`U_d=(\mathcal O/d\mathcal O)^\times`$。在范数为有理素数的高斯整数 $`\alpha=b+iv`$ 中，只数 $`b,v>0,\ N\alpha\le x`$。模 $`D_0\le x^{O(1)}`$ 若条件 $`E\subset U_{D_0}`$ 由若干子群陪集的指示函数线性组合给出，系数绝对值和为 $`T`$，且条件在两个坐标分别变号下不变，则

```math
\#\{\alpha:E\}=\operatorname{Li}(x)\Pr_{U_{D_0}}(E)
   +O\big(T\sqrt x\,\log^C(2xD_0)\big).
 \tag{1.10}
```

这里 $`E`$ 要求 $`N\alpha`$ 与 $`D_0`$ 互素。若原计数允许 $`N\alpha\mid D_0`$，差至多 $`2\omega(D_0)`$ 个正坐标表示。

证明如下。一个陪集指示的归一化乘法 Fourier 系数绝对值和恰为 1，因仅在子群的湮灭子上非零，每项模为指数的倒数。先计四个象限。每个一次素理想有四个生成元，不平凡于单位群的特征在它们上相加为零，其余特征降到射线类群，因为类数为 1。对任意这样的有限阶 Hecke 特征 $`\xi`$ 有

```math
\sum_{\substack{N\mathfrak p\le x\\\mathfrak p\nmid D_0}}\xi(\mathfrak p)
 =\mathbf{1}_{\xi=1}\operatorname{Li}(x)+O(\sqrt x\log^C(2xD_0)).
 \tag{1.11}
```

这里是单个特征的误差，不能代入整座类域的判别式。具体地，以射线类域的 Dedekind zeta 分解对本原有限阶因子用 ERH（非主因子整，主因子仅在 1 有极点）。固定基域次数 2，导子范数 $`\le D_0^2`$。对 $`-L'/L`$ 的截断显式公式，非平凡零点每单位高度有 $`O(\log(2D_0(\lvert t\rvert+2)))`$ 个，故高度 $`O(x^2)`$ 内 $`\sum_\rho \lvert x^\rho/\rho\rvert\ll\sqrt x\log^2(2xD_0)`$。可在半整数处用 Perron，取上下高度在 $`[x^2,x^2+1]`$ 及其负区间、距零点纵坐标 $`\gg1/\log(2xD_0)`$，移至 $`1/4`$。局部部分分式展开给三条新边上 $`L'/L\ll\log^2(2xD_0)`$，截断误差由每个整数范数的对数导数系数 $`\le2\Lambda(n)`$ 控制。留数除主极点外即上述零点和。删导子素因子、素理想幂及惰性二次素理想的费用均在误差内，再部分求和即得 (1.11)。四个象限均分，没有坐标为零的素数范数。生成元因子 4 与象限因子 $`1/4`$ 抵消，得 (1.10)。

模任意整数，$`N\alpha\equiv c`$ 的单位类条件是范数同态的一个纤维。$`r\mid b`$ 对 $`U_r`$ 是 $`i\mathbb F_r^\times`$ 这个陪集，两者交集为空或为子群交的陪集。CRT 与补集展开允许每个素数处常数个这样的运算，$`T\ll C^{\omega(D_0)}=x^{o(1)}`$。设

```math
h_0(r)=\Pr_{U_r}(r\mid b)=\frac1{r-\chi_4(r)},\qquad
 \mathcal L_0=\prod_r\frac{1-h_0(r)}{1-1/r}
 =L(1,\chi_4)\Psi(1)=\frac{\pi}{4}\Psi(1).
 \tag{1.12}
```

因 $`\lvert U_d\rvert=d\varphi(d)\prod_{r\mid d}(1-\chi_4(r)/r)`$，含 $`r=2`$ 时 $`\lvert U_2\rvert=2`$。对 $`(c,d)=1`$，

```math
P_d(c):=\Pr_{U_d}(N\alpha=c\bmod d,\ (b,d)=1)
  =B_d(c)/\lvert U_d\rvert=g(d;c)\prod_{r\mid d}(1-h_0(r)).
 \tag{1.13}
```

在奇 $`r`$ 处，条件于 $`r\nmid b`$ 的范数分布正是 $`g(r;\cdot)`$。这解释了两个筛事件的相关性。$`p\equiv5(8)`$ 需用完整的 $`P_8(5)=1/4`$。

**Selberg 平方权。** 对某族局部坏事件，平方自由 $`d`$ 上的交计数设为 $`XH_0(d)+R_d'`$，$`H_0`$ 乘性，$`0\le H_0(r)<1`$。取 $`Y>1`$，写

```math
G(Y)=\sum_{d\le Y}\mu^2(d)\prod_{r\mid d}\frac{H_0(r)}{1-H_0(r)}.
```

避开所有 $`r\le Y`$ 坏事件的数目至多

```math
\frac{X}{G(Y)}+\sum_{d\le Y^2}\mu^2(d)3^{\omega(d)}\lvert R_d'\rvert.
 \tag{1.14}
```

去掉零密度事件。令 $`w(d)=\prod_{r\mid d}H_0(r)/(1-H_0(r))`$。取 $`\lambda_1=1`$，对命中事件集合上的 $`(\sum_{d\le Y}\lambda_d)^2`$ 求和（只取由已命中素数构成的平方自由 $`d`$）。主二次型为 $`\sum_k w(k)^{-1}(\sum_{k\mid d}\lambda_d H_0(d))^2`$，由 $`1/H_0((d,e))=\sum_{k\mid(d,e)}1/w(k)`$ 得到。令内和为 $`\mu(k)w(k)/G(Y)`$，反演给 $`\lambda_1=1`$，且

```math
\lvert\lambda_d\rvert=\prod_{r\mid d}(1+w(r))
     \sum_{\substack{t\le Y/d\\ (t,d)=1}}\mu^2(t)w(t)/G(Y)\le1
```

（展开前积后全部在分母中）。同一最小公倍数的有序对至多 $`3^{\omega(d)}`$，这证明 (1.14)。

**一项一致求和。** 记 $`w_0(r)=h_0(r)/(1-h_0(r))`$。对 $`k\le x^{O(1)},\ 1\le T\le x`$ 有

```math
\sum_{\substack{e\le T\\ (e,k)=1}}\mu^2(e)w_0(e)
 =\mathcal L_0^{-1}\prod_{r\mid k}(1-h_0(r))\log T
  +O((\log(3L))^{C}).
 \tag{1.15}
```

抽出 $`\zeta(1+s)`$。好素数修正多项式为 $`(1+w_0(r)r^{-s})(1-r^{-1-s})`$，非常数系数为 $`O(r^{-2})`$。坏素数修正为 $`1-r^{-1-s}`$。修正系数的绝对和及对数一阶矩为 $`O((\log(3L))^C)`$，由 $`\prod_{r\mid k}(1+1/r)`$ 和 $`\sum_{r\mid k}(\log r)/r`$ 在 $`L^2`$ 两侧分估可见。与调和和卷积，超出 $`T`$ 的尾用 $`\log T\le\log e`$ 即得。主系数及倒数均为 $`(\log(3L))^{O(1)}`$ 以内。下文还用到同一证明对 $`\zeta(1+s)^2`$ 和对数二阶矩的版本。

#### 1.6　换筛成功的版本与九素数直接换序的缺口

固定 $`z=x^Z,\ y=x^Y,\ 0<Z<W<\Theta,\ W<Y,\ Y+2Z<1/2`$。令 $`S_q`$ 是 $`\mathcal A`$ 中 $`q\mid n,\ P^-(n)\ge z`$ 的项数，$`q`$ 为素数，$`P^-(1)=\infty`$。对 $`z\le q<x^W`$，以 (0.8) 和 (1.1) 上筛如前。对 $`x^W\le q<y`$ 记 $`t=\log q/L`$。下面证明

```math
S_q\ \le\ (1+o(1))\, X_{\mathcal A}h(q)V_h(z)
       \frac{1}{1/2-t-2Z-\epsilon}+\mathcal E_q,
 \qquad \sum_{x^W\le q<y}\lvert\mathcal E_q\rvert\ll x^{1-c_\epsilon}.
 \tag{1.16}
```

$`\epsilon>0`$ 足够小，$`c_\epsilon>0`$。对 $`h(q)=0`$ 直接用删项后的空集。这里只指定一个素因子 $`q`$，剩余积不要求固定的分解型。

**证明。** 在正象限改数范数为素数的 $`\alpha=b+iv`$。先固定 $`N\alpha\equiv c_q\bmod d_q,\ (b,d_q)=1`$。前两列 $`d_q=q,\ c_q=-a,N`$，第三列 $`d_q=8q,\ c_q\equiv5(8),1(q)`$。故 $`g(d_q;c_q)=\sigma h(q)`$，前两列 $`\sigma=1`$，末列 $`\sigma=1/2`$。令 $`D_q=x^{1/2-t-\epsilon},\ U=\sqrt{D_q}`$，有 $`z<U`$。素数 $`b\le U`$ 或 $`b\mid d_q`$ 可单独删去，且可对所有 $`q`$ **合计**删一次。每个 $`0<n\ll x`$ 只有 $`O(1/W)`$ 个此段因子，$`b\le x^{1/4}+x^Y+8`$ 的表示数至多 $`O((x^{1/4}+x^Y+8)\sqrt x)`$。其余 FI 素数至少有一个可用的正象限表示。

用 (1.14) 筛 $`r\le U,\ r\nmid d_q`$ 处的以下坏事件

```math
r\mid b\quad\text{或}\quad(r<z\ \text{且}\ r\mid n).
```

2 处 $`n`$ 一定为奇数（在高斯单位群计数中范数为奇），第三列 2 已在模中。若 $`r\mid a`$ 或 $`r\mid N`$，按所属列直接略去相应的第二事件。由 (1.13) 局部概率是

```math
H_0(r)=h_0(r)+(1-h_0(r))h(r)\mathbf{1}_{r<z}.
```

这已包含两事件交集。$`N\alpha=r`$ 的非单位特例可按 (1.10) 单独处理。对每个平方自由筛模 $`s\le D_q`$，先展开坏事件并集与单位限制，在模 $`\operatorname{lcm}(s,d_q)`$ 上用 (1.10)。主质量是 $`\operatorname{Li}(x) P_{d_q}(c_q)`$，余项 $`O(x^{1/2+o(1)})`$。合计至多

```math
x^{1/2+o(1)}\sum_{x^W\le q<y}D_q
 \le x^{1-\epsilon+o(1)}\sum_{q\le y}1/q.
```

令 $`w_h(r)=h(r)/(1-h(r))`$。精确的赔率分解为

```math
\frac{H_0(r)}{1-H_0(r)}=w_0(r)+\frac{w_h(r)}{1-h_0(r)}\mathbf{1}_{r<z}.
```

把选择第二项的素数之积记为 $`d`$。因 $`q>z`$ 且 $`h(2)=0`$，其中 $`d`$ 自动与 $`d_q`$ 互素。由 (1.15) 对内变量 $`e\le U/d,\ (e,dd_q)=1`$ 求和，$`d`$ 处的 $`1-h_0(r)`$ 恰好约去。于是

```math
\begin{aligned}
 G(U)&\ge
 \frac{\prod_{r\mid d_q}(1-h_0(r))}{\mathcal L_0}
 \sum_{d\mid\prod_{r<z}r}w_h(d)\log(U/d)
 -\frac{O((\log(3L))^C)}{V_h(z)}
 \\
 &=\frac{\prod_{r\mid d_q}(1-h_0(r))}{\mathcal L_0 V_h(z)}
 \left(\log U-\sum_{r<z}h(r)\log r-o(L)\right).
 \end{aligned}
 \tag{1.17}
```

这里 $`w_h`$ 按平方自由乘性延拓。只对 $`d\le U`$ 用 (1.15)，其余补入的主项非正，故是不等号。误差中 $`\prod_{r\mid d}(1-h_0(r))^{-1}\ll(\log(3L))^C`$。由 (0.6)，$`\sum_{r<z}h(r)\log r\le\log z+O(1)`$，对 $`N`$ 也一致。代入 (1.14)，用 $`2\mathcal L_0=\kappa_0`$，即得 (1.16)。若把两个上筛的常数直接相乘，就失去了 (1.17) 中的这一节省。

**代入权。** 取 $`\Theta=1/M,\ Z=\Theta/7,\ Y=3/10`$。在 (1.3) 中用 $`\lambda\uparrow r_0+1-1/Y`$。先让 $`\eta\uparrow\Theta,\ \epsilon\downarrow0`$，每一步都只用严格余量。小段罚和的上界系数是 $`F((\Theta-t)/Z)`$，大段用 (1.16)。因此只要

```math
\mathcal R=\frac1Y+\frac1{f(7)}
 \left[\int_Z^W\left(1-\frac tY\right)F((\Theta-t)/Z)\frac{dt}t
 +\int_W^Y\left(1-\frac tY\right)\frac{dt}{t(1/2-t-2Z)}\right]
 <r_0+1,
 \tag{1.18}
```

计数下极限（仍以 $`\mathfrak S(h)X_{\mathcal A}/L`$ 为单位）至少

```math
2M j(7)\,\frac{r_0+1-\mathcal R}{r_0+1-1/Y}.
 \tag{1.19}
```

普通 Richert 判据的 $`y<D`$ 在这里仅约束小段的右端点 $`x^W`$。大段的输入已换成 (1.10)。计算用 $`J`$ 的单调上和，见本节末。

| $`\Theta`$ | $`W`$ | $`\mathcal R`$ 严格上界 | $`r_0`$ | (1.19) 严格下界 |
|---|---:|---:|---:|---:|
| $`1/12`$ | .066 | 7.1922 | 7 | 8.16 |
| $`1/8`$ | .102 | 6.3848 | 6 | 5.27 |
| $`1/6`$ | .140 | 5.7981 | 5 | 1.78 |
| $`1/5`$ | .172 | 5.4175 | 5 | 4.29 |
| $`1/4`$ | .224 | 4.9442 | 4 | .52 |

故在基准行，**每个**固定偶移位、**每个**充分大偶数 $`N`$ 以及 $`p\equiv5(8)`$ 的商列，分别至少有 $`5.27\,\mathfrak S(h)X_{\mathcal A}/L`$ 个平方自由 $`P_6`$，并可取 $`P^-(n)\ge x^{1/56}`$。这里 $`z`$ 固定，趋近端点时改变的是 $`D`$。特别 $`p+2`$ 得到的结果强于 $`P_8`$。没有断言恰有六个因子。

**对 Chen 换序的审计。** 直接对 $`q_1\cdots q_9-2`$ 作普通素数上筛会遗失高斯素数的素坐标，只有两个素性尺度，天然规模 $`x/L^2`$，所需是 $`x/L^3`$。例如所有 $`\log q_i/L`$ 落在远离 0 的固定开盒且存在总和为 1 的内点，九元积在 $`[x/2,x]`$ 的个数按量级为 $`x/L`$（固定前八个，末个用素数定理，缩小盒即可得下界）。再给范数素性一个 $`1/L`$ 仍短一对数。给定积后，$`q_1\cdots q_9-2`$ 的高斯分解的坐标模 $`s`$ 也不是积的有理剩余类函数。例如 $`13,37`$ 同为 $`1\bmod12`$，正坐标分别为 $`2,3`$ 与 $`1,6`$，检验奇坐标是否被 3 整除给出相反结果。因此一个只看该有理类的识别规则已被反例否定。要直接换序，还须证明带九元素数积权的坐标分布，(T) 和普通素数的换序定理没有给出它。这是该估计的缺口，不能据此判定所有换筛失败。上面保留 $`q\mid n`$，对另外的因子只保留粗糙性，换到已经为素数的范数上筛坐标，避开了这个缺口。

#### 纸笔复算换筛余量

无需寻找全局最优点。只算基准行 $`M=8,\ W=0.102,\ Z=1/56,\ Y=0.3`$，就能严格分开 6 与 7。以下说明如何用有理数上和得到表中的向外舍入。把 $`j,J`$ 分段延拓，在 $`[1,2]`$ 上从 $`j=0,J=1`$ 开始。

在每个 $`[k,k+1]`$ 以中点为中心。若上一段的多项式为 $`\sum a_i t^i`$，本段导数系数为 $`b_i=(a_i-b_{i-1})/(k-1/2)`$，$`b_{-1}=0`$，积分常数由左端连续确定。对每个单段解析延拓到中点的单位复圆盘，递推分母模至少 $`1/2`$，从左端积分长度至多 $`3/2`$。故截至 $`k=9`$，函数模不超过 $`4^9`$。Cauchy 界给出在半径 $`1/2`$ 的 96 次截断尾小于 $`4^9 2^{-96}`$，导数尾小于 $`400\cdot4^9 2^{-96}`$。更明确地，本段前 96 次项只依赖上一段前 95 次项与左端值。因而截断误差只通过积分常数进入低阶系数。实区间上积分一个单位长、分母至少 1，已有函数误差每步至多加倍，再加两倍本段尾。对导数只需上段误差和本段导数尾。由此函数与导数的绝对误差均小于 $`10^{-18}`$。

对 (1.18)，设 $`l=(\Theta-W)/Z,\ b=1/2-2Z`$。小段积分除以 $`f(7)`$ 后为

```math
\frac1{j(7)}\int_l^6 J(h)
  \left(\frac1{7-h}+\frac{1-\Theta/Y}{h}\right)dh .
```

取 512 等分，在各段用右端 $`J`$ 并精确积有理核，所得是向上界，不需要猜测网格误差。大段积分为 $`U=\log(Y/W)/b+(1/b-1/Y)\log((b-W)/(b-Y))`$。故 $`\mathcal R`$ 的上界是 $`1/Y+(T+7U/K)/j(7)`$，$`T`$ 是还未除以 $`j(7)`$ 的上和。

具体地，令 $`u_i=l+i(6-l)/512`$，用

```math
T=\sum_{i=1}^{512}J(u_i)
 \left(\log\frac{7-u_{i-1}}{7-u_i}
 +(1-\Theta/Y)\log\frac{u_i}{u_{i-1}}\right).
```

对数把自变量约到 $`[1,2]`$ 后用第 6.1 节末的奇幂级数。用 $`0.5772156649015328<\gamma_E<0.5772156649015330`$，可由 $`H_{100}-\log100-1/200+\sum_{i=1}^7 B_{2i}/(2i\,100^{2i})`$ 和首遗漏项界得到。以正分母下端、正分子上端代入，512 段上和给出 $`6.3847906<1/Y+(T+7U/K)/j(7)<6.3847908`$。这是对上和的夹逼，故原积分满足 $`\mathcal R<6.3848`$。将上和代入 (1.19) 得下界 $`>5.27`$。故可以先固定足够小的 $`\epsilon`$ 和足够接近 $`1/8`$ 的内部水平，再取 $`x`$ 充分大。至此也补足第 6.1 节粗糙 $`P_6`$ 子族所用的下界。

### 6.3　最大素因子和四个 Brun–Titchmarsh 上界

#### 2.1　共同归一化和零频

设 $`d`$ 任意正整数，$`(b,d)=1,\ \gamma=\log d/L`$。令 $`\pi_F(x;d,b)=P_0(x;d,b)`$。定义同一个上界因子 $`K_*(\gamma)`$ 的含义为

```math
\begin{aligned}
 \pi_F(x;d,b)&\le (K_*(\gamma)+o(1))g(d;b)\pi_F^*(x),\\
 M_{\mathbb H}(x;d,b)&\le (K_*(\gamma)+o(1))g(d;b)\kappa_0 x/L .
 \end{aligned}
 \tag{2.1}
```

在各开放上端点以内的任意固定闭段一致，含 $`\gamma=0`$。$`g=0`$ 时两和为零。否则对 $`d\le x^{1/2-\delta}`$ 可只留 $`\ell\ge R=\sqrt x/L^{A}`$ 的素数。计极小坐标时用完整模盒，得 $`O(xL^{-A+O(1)}/d)`$，且 (0.5)–(0.7) 给 $`g(d;b)\gg1/(d(\log(3L))^C)`$。对全部内层高次幂，利用

```math
\sum_{u\bmod d}\rho_u(d,b)^2\ll_\epsilon d^{1+\epsilon}
 \tag{2.2}
```

和 Cauchy–Schwarz，其表示总数至多

```math
(\sqrt x/d+1)\,(x^{1/4}L)^{1/2}
 \left((1+\sqrt x/d)d^{1+o(1)}\right)^{1/2}
 \ll x^{7/8+o(1)}/d .
```

(2.2) 的证明在 $`r^k`$ 按 $`j=\min(v_r(b-u^2),k)`$ 分层。$`j>0`$ 时 $`u`$ 为单位，至多 $`4r^{k-j}`$ 个 $`u`$，各至多 $`4r^{j/2}`$ 根。$`j=0`$ 至多四根，再乘性合并。与 $`d`$ 不互素的 $`\ell`$ 如有 $`\Lambda(\ell)>0`$，只有 $`O(\omega(d)L)`$ 个素数幂，单个根数 $`\ll d^{1/2+o(1)}`$ 也足够。保留的大素数坐标均大于 $`d`$。

写 $`A_\ell=2\sqrt{x-\ell^2}`$，可换为半径向外光滑过渡的同类截面。零频是

```math
X_d=\frac1d\sum_{\substack{R\le\ell\le\sqrt x\\\ell\ {\mathrm{prime}}}}
           (\log\ell)\rho_\ell(d,b) A_\ell
   =(1+o(1))\frac{\pi x}{2}\frac{B_d(b)}{d\varphi(d)} .
 \tag{2.3}
```

证明为对单位群用乘法特征展开，$`T_\chi=\sum_u^*\rho_u(d,b)\bar\chi(u)`$。由 Parseval 与 (2.2)，$`\sum_\chi\lvert T_\chi\rvert\ll\varphi(d)d^{1/2+o(1)}`$。Dirichlet GRH 给出每个特征的素数对数和去主项后为 $`O(x^{1/4}L^2)`$，截面大小与变差皆 $`O(\sqrt x)`$，故 (2.3) 的算术误差 $`O(x^{3/4+o(1)}d^{-1/2})`$。当 $`d\le x^{1/2-\delta}`$ 有幂余量，主积分损失 $`O(xL^{-A})`$ 再乘局部因子。无需对诱导特征逐个假定 Weil 界。

对范数筛，令 $`\nu(e)=\#\{w\bmod e:w^2=-1\bmod e\}`$，素数处为 $`1+\chi_4(r)`$，特别 $`\nu(2)=1`$。排除 $`r\mid d`$，筛密度为 $`\nu(r)/r`$。模 4 素数定理保证一维筛的区间上条件，在任意固定幂 $`z_0=x^\xi`$ 有

```math
V_d^{\mathrm{norm}}(z_0)=\prod_{\substack{r<z_0\\r\nmid d}}(1-\nu(r)/r)
 =(1+o(1))\frac{e^{-\gamma_E}}{\log z_0}\frac d{\varphi(d)}\Psi(d).
 \tag{2.4}
```

这是逐素数恒等式 $`(1-\nu(r)/r)/(1-1/r)=1-\chi_4(r)/(r-1)`$。删去 $`r\mid d,\ r\ge z_0`$ 的尾只改 $`1+o(1)`$。取水平 $`E=x^\beta,\ z_0=E^{1/2}`$，则

```math
X_d V_d^{\mathrm{norm}}(z_0)F(2)
 =(1+o(1))\frac{2}{\beta}\,\frac{\pi x}{2L}
             \frac{\Psi(d)B_d(b)}{\varphi(d)^2}.
 \tag{2.5}
```

取 $`s=1`$ 用 $`V(E)F(1)`$ 也是同一常数。取 $`s=2`$ 可避免小 $`s`$ 的引用约定。范数素数小于 $`z_0`$ 时不能计入筛余量，但保留区间有 $`n\ge R^2>z_0`$。由 (0.2) 和 $`\log\ell=(1/2+o(1))L`$，半平面加权转到不同素数恰除以 $`(1+o(1))L`$。从 (2.5) 到 (2.1) 没有遗留 $`\Psi(d)`$ 或因子 2。

#### 2.2　上述的 A、B 两个范围

**A，Type I。** 用第 2.3 节的绝对余项形式。取径向非负光滑上包络，等于 1 于 $`[R^2,x]`$，上截止 $`x(1+L^{-A})`$，下截止可在 $`R^2/2`$。归一化导数只有对数损失，也可按倍增拆开。截面和 $`\ell`$ 上端同时作相应延伸。(2.3) 的主积分仅有相对 $`o(1)`$ 改变。这样避免把一个模数平均的硬边界估计误作逐模界。对平方自由 $`e\le E,\ (e,d)=1`$，$`e\mid n`$ 的零频是 $`X_d\nu(e)/e`$。若 $`\ell\mid e`$，真实及替代条件均迫使 $`\ell\mid m`$，且 $`e\mid n`$，总改动每模 $`O(x^{1/2+o(1)})`$，因为 $`m`$ 是大素数 $`\ell`$ 的倍数，计入 $`e`$ 的数目由 $`\tau(n)`$ 控制。这里绝不能在一般非单位上直接断言两种根条件等价。

由 (3.2) 对 $`e`$ 倍增块相加得

```math
\sum_{e\le E,\ (e,d)=1}\mu^2(e)\tau(e)^B\lvert R_{e,d}\rvert
 \ll x^\epsilon\sqrt{d E x},\qquad
 \sum_{d\sim Q}\max_{b}^{*}\sum_{e\le E,\ (e,d)=1}
 \mu^2(e)\tau(e)^B\lvert R_{e,d}\rvert\ll x^\epsilon Q^{3/2}\sqrt{E x}.
 \tag{2.6}
```

逐模比较 $`x/d`$，模块比较 $`x`$。两者给出同一充分条件 $`\beta+3\gamma<1`$。这条计算单独可用到 $`\gamma<1/3`$，在 $`1/4`$ 之后被 B 改善。取 $`\beta\uparrow1-3\gamma`$ 给

```math
K_A(\gamma)=\frac2{1-3\gamma}.
```

只对素数模求和至多从计数省对数。把 (2.6) 的逐模右边在同一块取均方再作 Cauchy 也不能省幂，常值误差向量使这一步取等。这个检验证明的是该余项预算的边界，没有证明真正的误差和饱和。

**B，固定 $`\ell`$。** 每个保留的 $`\ell`$ 与 $`d`$ 互素，且 $`\ell>E`$ 对 $`E=x^{1/2-\gamma-\epsilon}`$ 成立。对每个根 $`v\bmod d`$，在 $`m\equiv v(d)`$ 上筛，CRT 给出 $`\nu(e)`$ 条模 $`ed`$ 的类，区间误差每根 $`O(\nu(e))`$。总余项是

```math
\ll E L^C\sum_{\ell\le\sqrt x}\rho_\ell(d,b)
 \ll E\sqrt x L^{C'}.
```

最后使用整周期覆盖及单位范数的全圆锥点数 $`\ll d\prod_{r\mid d}(1+1/r)`$。没有逐根多付一个 $`d`$，也没有把根数当成常数。于是 (2.3)–(2.5) 给

```math
K_B(\gamma)=\frac2{1/2-\gamma}=\frac4{1-2\gamma}
 \quad(0\le\gamma<1/2).
```

上述两个极限表示先留固定指数余量再使余量任意小，等价于闭子区间上上界系数加 $`o(1)`$。A、B 在 $`\gamma=1/4`$ 相交。

#### 2.3　换到高斯素理想后得到更小常数

在 (1.10) 直接固定范数类和坐标与 $`d`$ 互素，四分之一平面的总质量为 $`\operatorname{Li}(x)P_d(b)`$。现在只筛实坐标，取 $`U=x^{(1/2-\gamma-\epsilon)/2}`$，$`r\mid d`$ 不筛。对 $`s\le U^2`$ 的总误差由 (1.10)、(1.14) 为 $`O(x^{1/2+o(1)}U^2)=O(x^{1-\epsilon+o(1)}/d)`$。由 (1.15)

```math
G(U)=(1+o(1))\mathcal L_0^{-1}\prod_{r\mid d}(1-h_0(r))\log U .
```

由 (1.13) 分子中的同一有限积消去。可预先丢掉小 $`\ell`$、高次幂及非单位坐标，费用见 §2.1。对半平面带权版本用 $`2\log\ell\le L`$。于是

```math
\boxed{K_G(\gamma)=\frac1{1/2-\gamma}=\frac2{1-2\gamma}}
 \qquad(0\le\gamma<1/2).
 \tag{2.7}
```

这里 $`\operatorname{Li}(x)\mathcal L_0/\log U\sim\kappa_0 x/((1/2-\gamma-\epsilon)L^2)`$。两种筛的区别在于要筛成素数的变量大小从 $`x`$ 变成 $`\sqrt x`$。这给出了优于 A 和 B 的真实界，但并未改写 (2.6) 的余项。

§3.3 还会证明在 $`\gamma<2/3`$ 的闭子区间上可用 $`K_{\mathrm{lat}}=4/\min((1-\gamma)/2,1-3\gamma/2)^2`$，特别在 $`\gamma\le1/2`$ 可统一用 64。超出有对数节省的范围，所有 $`d`$ 仍有 $`\pi_F(x;d,b)\le1+x/d,\ M_{\mathbb H}(x;d,b)\le 2L(1+x/d)`$，后式因奇素数每个至多四种半平面表示。若 $`(b,d)>1`$，每个候选素数必等于 $`(b,d)`$，故至多一个。不能要求任意大模数仍有一致的常数倍 $`x/(dL^2)`$，可把一个实际素数单独放进剩余类。

#### 2.4　对数质量和正比例

令 $`a\ne0`$ 固定，可奇可偶，$`n=p+a>0`$，定义 $`\pi_F^+(x;d,-a)`$ 加上这个正值限制。逐项用 $`\sum_{d\mid n}\Lambda(d)=\log n`$ 得

```math
\sum_{p\in\mathcal P_{\mathrm{FI}}(x),\ n>0}\log n
 =\sum_{d\le x+a}\Lambda(d)\pi_F^+(x;d,-a)
 =(1+o(1))\pi_F(x)L .
 \tag{2.8}
```

末式可限 $`p\ge x/L^3`$ 作下界。负移位不得把 $`p=-a`$ 混入除数和。对 $`r\mid a`$，$`r\mid n`$ 迫使 $`p=r`$，正值的总费用 $`O_a(1)`$。

**高次幂为 $`O_a(\pi_F(x))`$。** 取固定 $`0<\eta<\Theta`$。$`r^k\le x^\eta,\ k\ge2`$ 用 (0.3)，误差至多 $`L`$ 倍 BV 误差。主项中 $`\sum_{r,k\ge2}(\log r)g(r^k;-a)`$（$`r\nmid a`$）收敛，2 处也由 §0.2 收敛。更大的 $`d=r^k`$ 用 $`x/d+1`$。有

```math
\sum_{\substack{r^k\le T\\k\ge2}}\log r\ll \sqrt T\,\log^2(2T),\qquad
 \sum_{\substack{r^k>x^\eta\\ k\ge2}}\frac{\log r}{r^k}\ll x^{-\eta/2}L^2 .
```

第一式由逐次幂计数，第二式倍增求和，故尾部有幂余量。一次素数 $`r\le x^\eta`$ 则贡献

```math
\pi_F^*(x)\sum_{\substack{r\le x^\eta\\ r\nmid a}}g(r;-a)\log r+o(\pi_F(x))
 =\pi_F^*(x)(\eta L+O_a(1))+o(\pi_F(x)).
```

这已经单凭 BV 给出每个 $`c<\Theta`$ 的正比例，$`\Theta/2`$ 只是更保守的参照。

对 $`x^\eta<r\le x^c`$ 逐段用 (2.1)，由 (0.6) 和 Mertens 部分求和，除以 $`\pi_F(x)L`$ 后的上界为 $`\int_\eta^c K_*(t)\,dt+o(1)`$。因此只要

```math
\Delta=1-\Theta-\int_\Theta^c K_*(t)\,dt>0\qquad(c\ge\Theta),
 \tag{2.9}
```

先从下方逼近 $`\Theta`$ 就得到

```math
\liminf_{x\to\infty}
 \frac{\#\{p\in\mathcal P_{\mathrm{FI}}(x):p+a>0,\ P^+(p+a)>p^c\}}{\pi_F(x)}
 \ \ge\ \Delta .
 \tag{2.10}
```

因为一次素数 $`r>x^c`$ 每个 $`p`$ 的对数贡献合计至多 $`\log n\le\log(x+\lvert a\rvert)`$，且 $`r>x^c\ge p^c`$。也可用因子个数的粗界，但无需再损失 $`\lfloor1/c\rfloor`$。

#### 2.5　各条积分的精确零点与换序审计

记 $`b_0=1/2-\Theta`$。仅 B、先 A 后 B、以及 G 的零点依次为

```math
\begin{aligned}
 c_B&=\tfrac12-b_0 e^{-(1-\Theta)/2},\\
 H_A&=\tfrac23\log(4(1-3\Theta)),\qquad
 c_{AB}=\tfrac12-\tfrac14\exp(-(1-\Theta-H_A)/2),\\
 c_G&=\tfrac12-b_0 e^{-(1-\Theta)} .
 \end{aligned}
 \tag{2.11}
```

在 $`1/8`$ 处，$`c_{AB}=0.2809300332\ldots`$，而 $`c_G=1/2-(3/8)e^{-7/8}=0.3436767426\ldots`$。取 $`c=0.34367`$ 时 (2.9) 严格为正，故 (2.10) 给出正比例。

### 6.4　移位 Titchmarsh 除数和

#### 3.1　先定数量级，再求局部常数

正确数量级是

```math
T_a(x)\asymp_a \frac{x}{\log x},\qquad
 \sum_{\substack{\ell>0,\ m\in\mathbb Z\\ n=\ell^2+m^2\le x,\ n+a>0}}
       \Lambda(\ell)\Lambda(n)\tau(n+a)\asymp_a x\log x .
 \tag{3.1}
```

$`x/\sqrt{\log x}`$ 是 Landau–Ramanujan 两平方和整数计数的尺度。这里平均每个 FI 素数带来 $`\asymp_a\log x`$ 的除数权。“平均”是 (3.1) 的结论，不能用普通整数上 $`\tau`$ 的平均值替代证明，更不能声称其正常阶就是 $`\log x`$。以下先求预测常数，再给出同阶双边证明。

令 $`g_a(d)=\mathbf{1}_{(a,d)=1}g(d;-a)`$，非单位时按零定义。删 $`p\mid a`$ 的有限个例外，所有除数必须与 $`a`$ 互素。由 §0.2，

```math
\mathcal D_a=\prod_r(1-1/r)\left(1+\sum_{k\ge1}g_a(r^k)\right)
 =D_2(a)\prod_{r>2}\left(1-\frac1r+g_a(r)\right),
 \qquad C_{\mathrm{HL}}(a)=\kappa_0\mathcal D_a .
 \tag{3.2}
```

奇素数幂的和等于 $`g_a(r)/(1-1/r)`$，包括零密度情形。2 处直接计算如下。

| $`a`$ | $`p+a\bmod4`$ | $`1+\sum_{k\ge1}g_a(2^k)`$ | $`D_2(a)`$ |
|---|---:|---:|---:|
| $`0\bmod4`$，$`a\ne0`$ | 1 | 1 | $`1/2`$ |
| $`2\bmod4`$，含 $`+2,-2`$ | 3 | 1 | $`1/2`$ |
| $`1\bmod4`$，含 $`+1`$ | 2 | $`1+1=2`$ | 1 |
| $`-1\bmod4`$，含 $`-1`$ | 0 | $`1+1+1+\sum_{j\ge1}2^{-j}=4`$ | 2 |

更精确地，令 $`G_a(s)=\sum_{d\ge1}g_a(d)d^{-s}=\zeta(1+s)B_a(s)`$。奇素数的 $`B_a`$ 局部因子为 $`1+(g_a(r)-1/r)r^{-s}`$，2 处为

```math
(1-2^{-1-s})
 \begin{cases}
  1,&2\mid a,\\
  1+2^{-s},&a\equiv1\bmod4,\\
  1+2^{-s}+2^{-2s}/(1-2^{-1-s}),&a\equiv-1\bmod4 .
 \end{cases}
```

故 $`B_a`$ 在 $`\Re s>-1`$ 绝对收敛，$`B_a(0)=\mathcal D_a>0`$。以系数与调和和卷积，对 $`0<\sigma<1`$ 有

```math
\sum_{d\le y}g_a(d)=\mathcal D_a\log y+\gamma_E\mathcal D_a+B_a'(0)
              +O_{a,\sigma}(y^{-\sigma}).
 \tag{3.3}
```

例如尾和用 $`\log(d/y)\ll_\sigma(d/y)^\sigma`$，内段用 $`O(d/y)`$ 即可。完整双曲线的预测主项是
$`2\int \sum_{d\le\sqrt{t+a}}g_a(d)\,d\pi_F^*(t)`$，积分限于 $`t+a\ge1,\ t\le x`$，由 (3.3)、(0.4) 得 $`C_{\mathrm{HL}}(a)x/L`$。双 $`\Lambda`$ 半平面的对应预测首项为同一 $`C_{\mathrm{HL}}(a)xL`$，正象限减半。

#### 3.2　下界与平方项

精确双曲线公式为

```math
\tau(n)=2\sum_{\substack{d\le\sqrt n\\d\mid n}}1-\mathbf{1}_{n=\square}.
 \tag{3.4}
```

对不同 $`p`$，平方修正至多 $`O_a(\sqrt x)`$。固定 $`\eta<\min(\Theta,1/2)`$，只留 $`d\le x^\eta`$。若先用全区间 AP 和，需删 $`0<p+a<d^2`$，总误差不超过 $`2\sum_{n\le x^{2\eta}}\tau(n)\ll x^{2\eta}L`$。$`p+a\le0`$ 的有限项单独按每模 $`O_a(1)`$ 删，不能对 0 用除数界。由 (0.3)、(3.3) 得

```math
T_a(x)\ge (2\eta+o(1))C_{\mathrm{HL}}(a)x/L,\qquad
 \boxed{\liminf_{x\to\infty}\frac{T_a(x)}{C_{\mathrm{HL}}(a)x/L}\ge2\Theta}
 \quad(0<\Theta\le1/2).
 \tag{3.5}
```

基准行即 $`1/4`$。不能把开放水平直接代成端点的 BV。若只在 [Grimmelt, Thm. 1.3、Cor. 1.4](https://arxiv.org/pdf/1809.10008#page=6) 的固定对数幂模数范围内逐模取主项，(3.3) 只产生 $`\log\log x`$，对应 $`x\log\log x/L^2`$。此直接截断法要同阶下界确需正指数，不能由此推出所有别的证明也必须先有 BV。

#### 3.3　平方根附近的统一上界

固定坐标法中的 $`\int^{1/2} 2\,dt/(1/2-t)`$ 发散。即使把系数减半，(2.7) 仍不可积。下面在整个平方根邻域直接对 $`(\ell,m)`$ 作格点计数和一次二维 Selberg 上筛，不需关于随 $`\ell`$ 变化的多项式判别式的一致性假设。

**第一步，完整圆锥和。** 写 $`\mathbf e_d(t)=e^{2\pi i t/d}`$，令

```math
C_d(h)=\sum_{\substack{u,v\bmod d\\u^2+v^2\equiv b(d)\\ (u,d)=1}}
             \mathbf e_d(h_1u+h_2v),\qquad (b,d)=1 .
```

则对所有 $`d`$，

```math
\lvert C_d(h)\rvert\ll_\epsilon d^{1/2+\epsilon}(d,h_1,h_2)^{1/2}.
 \tag{3.6}
```

给出包括 2 的证明。先不加单位限制，按 CRT 只需 $`d=r^k`$。以加法特征展开圆锥，频率 $`a'=r^j A,\ j<k,\ A`$ 为模 $`R=r^{k-j}`$ 单位。两个一维 Gauss 和都要求 $`r^j\mid h_1,h_2`$，各降模并提出 $`r^j`$，置 $`H_i=h_i/r^j`$。奇 $`r`$ 时，配方后两个 Gauss 和之积等于一个绝对值为 $`R`$、与 $`A`$ 无关的常数乘
$`\mathbf e_R(-\overline{4A}(H_1^2+H_2^2))`$，因为两个相同的二次符号相乘为 1。加上 $`\mathbf e_R(-bA)`$ 再对 $`A`$ 求和，由[经典 Kloosterman 和的 Weil–Salié 界，式 (1.4)](https://doi.org/10.1112/jlms.70291) 得本层至多

```math
\frac{r^{2j}R}{r^k}\,\tau(R)\sqrt R
 =\tau(R)r^{k/2}r^{j/2}.
```

用到的一般式是 $`\lvert S(a,b;R)\rvert\le\tau(R)\sqrt{R(a,b,R)}`$，此处第一个系数为单位。$`R=2,4`$ 直接以绝对常数估计。$`R=2^s,\ s\ge3`$ 时，平移 $`R/2`$ 强制 $`H_i`$ 偶。配方后相位为 $`\mathbf e_R(-\bar A\sum_i(H_i/2)^2)`$。纯 Gauss 和的平方为 $`2R i^A`$，可由 $`s=2,3`$ 直接计算及 $`G(A;2^s)=2G(A;2^{s-2})`$（$`s\ge4`$，奇项平移 $`2^{s-2}`$ 抵消）验证。故第一系数变为 $`-b+2^{s-2}`$，仍为奇数。零频 $`a'=0`$ 仅在 $`r^k\mid h_1,h_2`$ 存在，贡献 $`r^k`$。各层相加得无单位限制的 (3.6)。

最后在 $`r^k`$ 减去 $`r\mid u`$ 的部分，即把第一频率替换为 $`h_1+t r^{k-1}`$，对 $`t\bmod r`$ 取平均。若公因子增大，只可能从 $`r^{k-1}`$ 增至 $`r^k`$，且至多一个 $`t`$ 如此。平均损失至多绝对常数，CRT 后所有常数和除数幂被 $`d^\epsilon`$ 吸收。

**第二步，子格的误差与形状无关。** 设 $`T=\sqrt x`$，取固定非负 $`C^\infty_c(\mathbb R^2)`$ 函数 $`\Phi`$ 上包络单位圆盘的第一象限，$`\int\Phi\le\pi/4+\epsilon_0`$，最后令 $`\epsilon_0\downarrow0`$。对整数满秩矩阵 $`B`$，$`\lvert\det B\rvert=H,\ (H,d)=1`$，子格 $`\Lambda=B\mathbb Z^2`$。在格点 $`w\in\Lambda`$ 上以 $`\Phi(w/T)`$ 计同一模 $`d`$ 条件，得

```math
\frac{x\int\Phi}{H}\frac{B_d(b)}{d^2}
 +O_{\epsilon,\Phi}\!\left(d^\epsilon(\sqrt d+T/\sqrt d)\right).
 \tag{3.7}
```

事实上按 $`w=Bz,\ z\bmod d`$ 分组 Poisson，频率 $`h\in\mathbb Z^2`$ 对应 $`\widehat\Phi(TB^{-t}h/d)`$，圆锥和的频率是 $`\pm B^{-t}h\bmod d`$，公因子没有改变。公共因子 $`T^2/(Hd^2)`$ 乘零频即主项。对偶格 $`\Lambda^*`$ 余体积为 $`1/H`$，包含于 $`H^{-1}\mathbb Z^2`$。半径 $`R`$ 内的非零点数 $`\ll H(R^2+R)`$。可取最短向量长 $`\lambda\ge1/H`$，沿其平行线计数，线距 $`1/(H\lambda)`$，且 $`\lambda\ll H^{-1/2}`$ 由平面 Minkowski 定理。于是非零点至多 $`O(R/\lambda+H\lambda R+HR^2)`$。用 Schwartz 衰减分环及 $`(d,h_1,h_2)^{1/2}\le\sum_{j\mid d,\ j\mid h_1,h_2}j^{1/2}`$，非零频总误差至多

```math
\ll_{\epsilon,\Phi}\frac{T^2d^{1/2+\epsilon}}{Hd^2}
 \sum_{j\mid d}j^{1/2}H\left(\frac{d^2}{T^2j^2}+\frac d{Tj}\right).
```

调整 $`\epsilon`$ 即 (3.7)。$`B^{-t}`$ 在 Fourier 变换内按实矩阵计算，在圆锥和内按模逆计算。两者的区别保证了这一步适用于斜长格。

**第三步，筛坐标和范数。** 对 $`r\nmid d`$，坏事件是 $`r\mid u`$ 或 $`r\mid u^2+v^2`$。当 $`r\equiv1(4)`$ 时为三条过原点的不同直线的并，当 $`r\equiv3(4)`$ 只有 $`u=0`$ 这一条（范数零点已包含在内），$`r=2`$ 为两条直线。局部好概率为

```math
1-H_2(r)=(1-1/r)(1-(1+\chi_4(r))/r)
          =(1-1/r)^2(1-\chi_4(r)/(r-1)).
 \tag{3.8}
```

对 $`r\mid d`$ 置 $`H_2(r)=0`$。任意平方自由 $`s`$ 的坏事件交由容斥写成至多 $`7^{\omega(s)}`$ 个子格，指数只含 $`s`$ 的素因子（允许平方），所以 (3.7) 适用。零频由 CRT 恰相乘，$`X=(\int\Phi)x B_d(b)/d^2`$。取 $`U=x^{\beta/2}`$，(1.14) 的总余项

```math
\ll x^{\beta+o(1)}(\sqrt d+\sqrt{x/d})=o(x^{1-\epsilon'}/d)
 \quad\text{若}\quad
 0<\beta<\min(1-3\gamma/2,(1-\gamma)/2)
 \tag{3.9}
```

且有固定余量。$`s`$ 含 $`r\mid d`$ 时不用这项。由 (3.8) 抽出 $`\zeta(1+s)^2`$（这里 $`s`$ 作复变量）得

```math
G(U)=(1+o(1))\frac{(\log U)^2}2
                  \frac{\varphi(d)^2}{d^2\Psi(d)}.
 \tag{3.10}
```

具体地，赔率为 $`(2+\chi_4(r))/r+O(r^{-2})`$。因此还要抽出 **$`L(1+s,\chi_4)`$** 才能用绝对收敛的余积，不能直接声称一次项为 $`2/r+O(r^{-2})`$。好素数修正因子为
$`(1+w_2(r)r^{-s})(1-r^{-1-s})^2(1-\chi_4(r)r^{-1-s})`$，$`w_2=H_2/(1-H_2)`$，非常数系数绝对和 $`O(r^{-2})`$。坏素数 $`r\mid d`$ 用 $`w_2=0`$。同 (1.15)，绝对系数和与前两阶对数矩至多 $`(\log(3L))^C`$。模型和

```math
\sum_{abc\le y}\frac{\chi_4(c)}{abc}
       =\tfrac12 L(1,\chi_4)\log^2 y+O(\log(2y))
```

由先求 $`c`$ 和得出，误差 $`\sum_{ab\le y}O(1/y)\ll\log(2y)`$。卷积后在零点代入修正积得 (3.10)。

**小素数和非单位的逐模费用。** 素数范数 $`\le U`$ 的表示为 $`O(U)`$。实坐标为素数或素数幂且底数 $`\le U`$ 或整除 $`d`$ 的，至多 $`O((U+\omega(d))L)`$ 个坐标。每个对应的第二坐标数 $`\ll (1+\sqrt x/d)d^{1/2+o(1)}`$，由 (2.2) 的单根层界。结合 (3.9) 均为 $`o(x/(dL^J))`$ 对每个固定 $`J`$。例如 $`d\le\sqrt x`$ 比较 $`U\sqrt{x/d}`$ 和 $`x/d`$，$`d\ge\sqrt x`$ 比较 $`U\sqrt d`$ 和 $`x/d`$。其余内层素数幂仍在上筛中，每个权至多 $`L/2`$，计半平面乘 2。外层取真素数，故没有轴项。非负上包络可能多计其他象限的点，已由面积控制。

现在将 (3.7)–(3.10) 代回 (1.14)，先让 $`\epsilon_0\downarrow0`$，再令 $`\beta`$ 逼近严格上端点。正象限上界为 $`(1+o(1))\pi x H(d,b)/(2\log^2 U)`$（按面积极限理解）。得到 (2.1) 的补充上界

```math
K_{\mathrm{lat}}(\gamma)=
 \frac4{\min(1-3\gamma/2,(1-\gamma)/2)^2},
 \qquad 0\le\gamma<2/3 .
 \tag{3.11}
```

特别对所有 $`d\le\sqrt{x+\lvert a\rvert}`$ 可用 $`64+o(1)`$。直接取任意固定 $`\beta<1/4`$ 后逼近即可，故覆盖 $`d`$ 略大于 $`\sqrt x`$ 的情形。以上证明绕开了固定 $`\ell`$ 时 $`\ell^2+a=0`$ 的退化和 Henriot 判别式平均问题。

#### 3.4　显式上界与双加权和

在 (3.4) 中把上限放大到 $`\sqrt{x+\lvert a\rvert}`$。对删去的 $`p\mid a`$ 应按原除数和计 $`O_a(1)`$，而非在每模放大。对 $`d\le x^\eta`$ 用 (0.3)，其余用 (2.7) 与 (3.11) 的较小者。由 (3.3)，对分段连续的固定有界函数 $`\phi`$，

```math
\frac1L\sum_{x^u<d\le x^v}g_a(d)\phi(\log d/L)
 \longrightarrow \mathcal D_a\int_u^v\phi(t)\,dt
```

（分割区间后夹逼）。在 $`t_*=1/2-1/64`$ 切换，得到

```math
\boxed{
 \limsup_{x\to\infty}\frac{T_a(x)}{C_{\mathrm{HL}}(a)x/L}
 \le 2\left(\Theta+\int_\Theta^{1/2}
       \min\{(1/2-t)^{-1},64\}\,dt\right)
 =2\big(\Theta+\log(64(1/2-\Theta))+1\big)}
 \tag{3.12}
```

最后一个等号适用于表中五行。对 $`\Theta\ge t_*`$ 应保留积分式。使用 (3.11) 后不存在 $`\log\log x`$ 损失。这里给出了显式极限常数，没有给出有效起始点。

双加权半平面中，两层高次幂的总量 $`\ll x^{3/4+o(1)}`$，因 $`\tau(n+a)\le x^{o(1)}`$ 对正值一致，使用第 2.1 节的计数即可。含坐标 2 的例外同理为 $`O(x^{1/2+o(1)})`$。给定 $`0<\delta<1/4`$，删 $`\ell<x^{1/2-\delta}`$ 的总带权贡献及 $`L^2`$ 倍相应无权贡献皆 $`\ll x^{1-\delta+o(1)}`$。其余表示 $`p\ge\ell^2`$，两符号的合权满足

```math
(1-2\delta)^2 L^2\le2\log\ell\log p\le L^2.
```

用 (3.5)、(3.12) 后令 $`\delta\downarrow0`$，双加权半平面和为 $`(1+o(1))L^2 T_a(x)`$。因此 (3.1) 及同一对归一化常数均成立。

#### 3.5　渐近式所差的量

由双曲线恒等式，完整渐近等价于固定类 $`-a`$ 的有符号误差在 $`d\le\sqrt{x+\lvert a\rvert}`$、区间 $`[d^2-a,x]\cap[2,x]`$ 上求和为 $`o(x/L)`$。若所有固定 $`\eta<1/2`$ 都有 (0.3)，让 $`\eta`$ 上升到一半，(3.11) 控制的余段积分趋零，已经足够。

#### 3.6　用定理 B 收紧上下界

现在使用定理 B，其所需形式为对共同的固定剩余类 $`-a`$，若

```math
\theta_0=1/8\le\theta<\theta_1=3/23,\qquad
 4(\theta-\theta_0)<\sigma<1/4-3\theta/2,
```

则 (0.3) 在 $`d=rs,\ r\le x^{\theta-\sigma},\ s\le x^\sigma`$ 的模数集合上有绝对误差和界。只要求存在一个分解。这不包括 $`x^{\theta_0}<q\le x^{\theta_1}`$ 的素数模，不能据此修改 (2.11) 的起点。

这项输入可将 (3.5) 和 (3.12) 的基准行加强为

```math
\liminf\frac{T_a(x)}{C_{\mathrm{HL}}(a)x/L}\ge \frac14+2\rho_*>0.25934,
 \qquad
 \limsup\frac{T_a(x)}{C_{\mathrm{HL}}(a)x/L}
 \le 2(1/8+\log24+1)-\frac{10}3\rho_*<8.591 ,
 \tag{3.14}
```

其中

```math
\rho_*=(\theta_1-\theta_0)
 \left(1-\frac2{19}(1+\log(7/5))\right).
```

证明的关键是对**不同模数**作下界，不把分解数误作模数权。

令 $`c_0=5/92,\ b_* =4(\theta_1-\theta_0)=1/46`$，有 $`2b_*<c_0,\ 3c_0>\theta_1`$。分割 $`[\theta_0,\theta_1]`$ 为宽度 $`\epsilon`$ 的小段，先略去最末两段。对一段 $`(u,v]`$ 取 $`\theta=v+\epsilon,\ b=4(\theta-\theta_0)+\epsilon`$。若 $`x^u<d\le x^v`$ 有因子 $`s`$ 的指数在 $`[b,c_0]`$，用这一闭区间中间距至多 $`\epsilon`$ 且包含两端的有限网格，向上取 $`\sigma`$ 使 $`\log s/L\le\sigma\le\log s/L+\epsilon`$。则 $`d/s\le x^{\theta-\sigma}`$，且 (F) 成立。对固定网格先取 $`x\to\infty`$，在网格的有限个集合上分配每个模数一次即可。

其余模数的所有 $`\le x^{c_0}`$ 素因子（含重数）之积 $`m`$ 小于 $`x^b`$。否则或有单个因子在指定区间，或逐个乘入指数 $`<b`$ 的因子首次跨过 $`b`$，仍小于 $`2b<c_0`$。故 $`d=mQ`$，其中 $`Q`$ 为一个或两个 $`>x^{c_0}`$ 的素数之积，因为 $`3c_0>\theta_1`$。由 (0.6)、(3.3) 及素数 Mertens 定理，遗漏模数的 $`g_a`$ 质量除以 $`\mathcal D_a L`$ 后，上极限至多

```math
\int_u^v\int_0^b
  \frac{1+\max\{0,\log((t-y-c_0)/c_0)\}}{t-y}\,dy\,dt .
```

这里 $`t-y>c_0`$，$`y=\log m/L`$ 的极限测度是 $`dy`$。大素数指数的测度是 $`dz/z`$，两素数项在 $`w=t-y>2c_0`$ 时给
$`\tfrac12\int_{c_0}^{w-c_0}dz/(z(w-z))=w^{-1}\log((w-c_0)/c_0)`$。相同大素数的平方由 (0.7) 的 $`O(\sum_{q>x^{c_0}}q^{-2})`$ 吸收。以上极限也可直接用固定小长方体夹逼，边界零测，所有大素数变量远离 0。

求和令 $`\epsilon\downarrow0`$，$`b`$ 趋于 $`4(t-\theta_0)`$。用 $`t-y\ge\theta_0-b_*`$ 的极限下界及 $`(\theta_1-c_0)/c_0=7/5`$，遗漏质量至多

```math
\frac{1+\log(7/5)}{\theta_0-b_*}\int_{\theta_0}^{\theta_1}4(t-\theta_0)\,dt
 =(\theta_1-\theta_0)\frac2{19}(1+\log(7/5)).
```

故可多取至少 $`\rho_*`$ 的主项质量。双曲线下端错误在 $`\theta_1<1/2`$ 仍有幂余量。上界则能在同一子集把 $`K_G(t)\ge8/3`$ 换成 1，节省至少 $`2(8/3-1)\rho_*`$。这证明 (3.14)，没有从一个可分解模数估计推断全模数分布。

### 6.5　移位 Erdős–Kac、重数差和 Kubilius 模型

本节恢复 $`G(d,c)=g(d;c)`$，$`\lambda=\log\log x`$。先用截断中心矩看见正态律，再用整条赋值向量得到定量距离。最后检验何种统计量仍会受大素数影响。

#### 4.1 样本和矩的精确公式

固定 $`a\in\mathbb Z\setminus\{0\}`$。在 $`\lvert a\rvert+1<p\le x`$ 的 FI 素数上取均匀概率 $`\mathbb P_x`$，令 $`n=p+a,\ X=x+\lvert a\rvert`$。这样 $`n\ge2`$，且 $`(n,a)=1`$。原问题在 $`p+a\le0`$ 处没有自然定义，删去上述有限例外或任意有限地补定义都不影响极限。定义乘法函数

```math
h_a(d)={\mathbf{1}}_{(d,a)=1}G(d,-a),\qquad
 e_d=\mathbb P_x(d\mid n)-h_a(d), \tag{4.1}
```

其中非单位处直接赋零。$`\sum_{d\le x^\theta}\tau(d)^B\lvert e_d\rvert\ll_{A,B,a,\theta}L^{-A}`$，因为删点每模只增加 $`O_a(1/P(x))`$。记 $`h_q=h_a(q)`$，以下 $`q`$ 总是素数。令

```math
\omega_z(n)=\sum_{q\le z}{\mathbf{1}}_{q\mid n},\quad
 \mu_z=\sum_{q\le z}h_q,\quad \sigma_z^2=\sum_{q\le z}h_q(1-h_q).
```

由 (0.2) 及 Meissel–Mertens 素数常数 $`M`$ 的定义，

```math
\mu_z=\log\log z+M+c_{\mathrm{loc}}(a)+o(1),\quad
 c_{\mathrm{loc}}(a)=\sum_q(h_q-1/q),\quad
 \sigma_z^2=\mu_z-\sum_q h_q^2+o(1). \tag{4.2}
```

两级数绝对收敛。2 的均值修正是 $`+1/2`$（$`a`$ 奇）或 $`-1/2`$（$`a`$ 偶）。所有 $`q\mid a`$ 都贡献 $`-1/q`$。

取独立 $`B_q\sim{\mathrm{Bernoulli}}(h_q)`$。下式给出包括所有重复素数的**精确**中心矩。令 $`D_j`$ 为由至多 $`j`$ 个不超过 $`z`$ 的不同素数组成的平方自由数，$`{j\brace r}`$ 为第二类 Stirling 数，约定 $`e_1=0`$。则

```math
\begin{aligned}
 \mathbb E_x(\omega_z-\mu_z)^k
 &= k![t^k]\prod_{q\le z}\big((1-h_q)e^{-h_qt}+h_q e^{(1-h_q)t}\big)\\
 &\quad+\sum_{j=1}^k {k\choose j}(-\mu_z)^{k-j}
       \sum_{d\in D_j}\omega(d)!\,{j\brace\omega(d)}\,e_d.
\end{aligned} \tag{4.3}
```

确实，有序 $`j`$ 元组支持恰为给定的 $`r`$ 个素数的计数是从 $`j`$ 个位置到 $`r`$ 个标签的满射数，至多 $`r^j`$。以 $`z=x^{1/(20k)}`$ 为例，所有 $`d\le z^k=x^{1/20}`$，故第二行的绝对值至多 $`(\mu_z+k)^k\sum_{d\le z^k}\lvert e_d\rvert`$。若 $`k\le c\lambda^{1/3}`$，前因子为 $`\exp(o(\lambda))=L^{o(1)}`$，可获任意 $`O_A(L^{-A})`$ 误差。也可取 $`z=x^{\theta/(2k)}`$。

[Granville–Soundararajan，命题 3、4](https://arxiv.org/pdf/math/0606039#page=6) 的记号中 $`h(d)/d=h_a(d)`$，素数集取 $`q\le z`$，强加法系数为 1。令 $`C_k=2^{k/2}\Gamma((k+1)/2)/\sqrt\pi`$。对 $`1\le k\le c\lambda^{1/3}`$（任意固定 $`0<c<1`$，$`x`$ 充分大），$`\sigma_z^2=\lambda-\log(20k)+O_a(1)`$，故 $`k\le\sigma_z^{2/3}`$。其结论是

```math
\mathbb E_x(\omega_z-\mu_z)^k=
 \begin{cases}
 C_k\sigma_z^k(1+O(k^3/\sigma_z^2))+O_A(L^{-A}), & k\ {\mathrm{even}},\\
 O(C_k\sigma_z^k k^{3/2}/\sigma_z)+O_A(L^{-A}), & k\ {\mathrm{odd}}.
 \end{cases} \tag{4.4}
```

为直接核对主项，可把 (4.3) 首行的母函数取对数。其二次项为 $`\sigma_z^2 t^2/2`$，次数 $`j\ge3`$ 的系数绝对值 $`\le C_0^j\sigma_z^2`$。这是因为单个中心 Bernoulli 的所有阶数 $`\ge2`$ 的绝对矩都不超过其方差，在固定小复圆盘上展开 $`\log(1+w)`$ 再用 Cauchy 界即可。抽取若干 $`j\ge3`$ 的项，重数 $`m_j`$，总次数 $`d=\sum j m_j`$，余下配对。除以 $`C_k\sigma_z^k`$ 后，配对比值中的因子为

```math
2^{d/2}\Gamma(k/2+1)/\Gamma((k-d)/2+1)\le (C_1\sqrt{k})^d
 \quad(k-d\ge0\text{ 为偶数}),
```

由 Gamma 递推与半阶的对数凸性成立。故余项由 $`\prod_{j\ge3} b_j^{m_j}/m_j!`$ 求和控制，其中 $`b_j=\sigma_z^2(C_2\sqrt{k}/\sigma_z)^j`$。有 $`b_3=O(k^{3/2}/\sigma_z)=O(1)`$，$`\sum_{j\ge4} b_j=O(k^2/\sigma_z^2)`$。偶数阶除纯配对外至少有两项三次或一项四次以上，奇数阶至少有一项，指数级数求和即得 (4.4)。相对矩误差趋零的区间是 $`k=o(\lambda^{1/3})`$，不能把边界上的 $`O(1)`$ 写成 $`o(1)`$。

对删点后的**每个**样本，

```math
0\le\Omega(n)-\sum_{q\le z}\nu_q(n)
 \le \frac{\log X}{\log z}=O(k),\qquad
 0\le\omega(n)-\omega_z(n)\le \frac{\log X}{\log z}. \tag{4.5}
```

对所有 $`p\le x`$ 只要 $`p+a\ge1`$，包含全部素数的 (4.5) 仍成立。固定 $`k`$ 时由二项式和 Hölder，用同一个截点的偶数阶矩控制低阶矩（必要时用 $`2k`$，此时 $`z^{2k}=x^{1/10}`$）。(4.2)–(4.5) 因而给出 $`(\omega-\lambda)/\sqrt\lambda`$ 的全部固定阶高斯矩。正态律矩确定，得到上述对每个实数 $`u`$ 的 $`\Phi(u)`$ 极限。增长阶下 (4.5) 仍为 $`o(\sqrt\lambda)`$，分布函数误差另在 §4.3 证明。

#### 4.2 重数修正的极限

由 $`\Omega(n)-\omega(n)=\sum_{q^j\mid n,\ j\ge2}1`$，得到

```math
\boxed{\ \mathbb E_x(\Omega(n)-\omega(n))
   = C_{\Omega-\omega}(a)+o(1),\qquad
 C_{\Omega-\omega}(a)=2{\mathbf{1}}_{a\equiv-1(4)}
       +\sum_{\substack{q>2\\q\nmid a}}\frac{G(q,-a)}{q-1}\ }. \tag{4.6}
```

证明分三个区域。

1. $`q^j\le x^{1/10}`$。不同素数幂是不同模数，(4.1) 给出总误差 $`O_A(L^{-A})`$。主项趋向绝对收敛的 $`\sum_q\sum_{j\ge2}h_a(q^j)`$（此处 $`q`$ 遍历所有素数，$`j\ge2`$）。奇素数项为几何级数，2 处在 $`a\equiv-1\bmod4`$ 时为 $`1+1/2+1/4+\cdots=2`$，其他情形为零。
2. $`q\le x^{1/30},\ q^j>x^{1/10}`$。取最小的 $`j_0`$ 使 $`q^{j_0}>x^{1/15}`$，于是 $`q^{j_0}\le x^{1/10}`$。所有这些 $`j`$ 都要先通过 $`q^{j_0}\mid n`$。每个 $`q`$ 的指数总数至多 $`\log X/\log 2`$。由 $`h_a(q^j)\ll q^{-j}`$ 和 (4.1)，此区贡献 $`\ll L(x^{1/30-1/15}+L^{-A})=o(1)`$。
3. $`q>x^{1/30}`$ 且 $`q^2\mid n`$。平移是单射，所有此类样本的数目至多 $`\sum_{q>x^{1/30}}\lfloor X/q^2\rfloor\ll x^{29/30}`$。每个样本的总重数至多 $`\log X/\log2`$，除以 $`\asymp x/L^2`$ 后仍为 $`o(1)`$。

尤其 $`p-1`$ 必含 $`4`$，$`p+1`$ 恰含一个 2，$`p+2`$ 为奇数。Markov 不等式和 (4.6) 给 $`(\Omega-\omega)/\sqrt\lambda\to0`$ 依概率成立。故对 $`f=\omega,\Omega`$ 和所有 $`u\in\mathbb R`$，

```math
\frac{\#\{p\in\mathcal P_{\mathrm{FI}}: \lvert a\rvert+1<p\le x,\quad
      (f(p+a)-\lambda)/\sqrt\lambda\le u\}}{P(x)}
 \longrightarrow \Phi(u)=\frac1{\sqrt{2\pi}}\int_{-\infty}^u e^{-t^2/2}\,dt.
 \tag{4.7}
```

#### 4.3 完整赋值的总变差与定量正态逼近

令 $`Z_q`$ 相互独立，$`\Pr(Z_q\ge j)=h_a(q^j)`$（$`j\ge1`$）。对 $`q\mid a`$ 它恒为零。若 $`a`$ 奇，$`Z_2`$ 在 $`a\equiv1\bmod4`$ 时恒为 1，在 $`a\equiv-1\bmod4`$ 时等于 2 加上尾概率为 $`2^{-j}`$ 的非负几何变量。对任意固定 $`0<\theta<1/8`$，有常数 $`c_\theta>0`$ 使得对 $`2\le y\le x,\ u_y=\log x/\log y`$，

```math
d_{\mathrm{TV}}\big((\nu_q(n))_{q\le y},(Z_q)_{q\le y}\big)
       \ll_{a,\theta,A} e^{-c_\theta u_y}+L^{-A}. \tag{4.8}
```

取是否非零的像即得相应向量。可参照 [Ford 的移位素数模型](https://www.ford126.web.illinois.edu/wwwpapers/Kubiliusshift.pdf) 和 [Gorodetsky，Theorem 2.3](https://arxiv.org/pdf/2608.14190#page=5)。下面给出较弱速率的直接证明，以便核查非均匀的 2 进层。

按 $`a`$ 偶、$`a\equiv1(4)`$、$`a\equiv-1(4)`$ 分别令 $`b=1,2,4`$，把 $`n`$ 换成 $`n/b`$。新的尾函数为 $`h(d)=h_a(bd)`$，仍乘法，$`h(1)=1`$，新误差为 $`e_{bd}`$。删去恒为零的坐标。对剩下的 $`q`$，各层条件概率 $`h(q^{j+1})/h(q^j)<1`$ 且一致为 $`1/q+O(1/q^2)`$，包括 $`j=0`$。取 $`R=D=x^{\theta/3}`$。对每个只含 $`q\le y`$ 的 $`d\le R`$，事件“小素数部分恰为 $`d`$”就是 $`d\mid n/b`$ 且 $`(n/(bd),\prod_{q\le y}q)=1`$。删去的坐标可忽略。用基本引理筛后一个条件，局部概率为 $`h(dq)/h(d)`$，乘积条件对 $`d`$ 一致。得到该事件概率

```math
h(d)\prod_{q\le y}\left(1-\frac{h(dq)}{h(d)}\right)
       (1+O(e^{-c_\theta u_y}))
   + O\left(\sum_{r\le D}\tau(r)^{O(1)}\lvert e_{bdr}\rvert\right). \tag{4.9}
```

当 $`u_y`$ 有界时放大 (4.8) 的常数即可。第一项的主部正是模型概率。求和后 $`bDR\le x^\theta`$，同一模数的重数至多其除数个数，故误差总和符合 (4.8)。

在已经减去确定性 2 进部分的模型中，记小素数部分为 $`Y`$。取 $`\eta=1/(2\log y)`$。利用尾和公式
$`\mathbb E q^{\eta Z}=1+(q^\eta-1)\sum_{j\ge1}q^{(j-1)\eta}\Pr(Z\ge j)`$，
有 $`\log\mathbb E Y^\eta\ll\sum_{q\le y}(q^\eta-1)/q\ll1`$，因为 $`q^\eta\le\sqrt e<2`$，且 $`\sum_{q\le y}\log q/q\ll\log y`$。所以 $`\Pr(Y>R)\ll e^{-\theta u_y/6}`$。离散总变差等于模型概率减真实概率的正部之和，大 $`d`$ 只需模型尾界。这就证明了 (4.8)。

**范围的逆向检验。** 若某子列 $`y\ge x^\epsilon`$，模型在 $`x^{\epsilon/2}<q\le x^\epsilon`$ 内的非零个数趋于 $`{\mathrm{Poisson}}(\log2)`$，因为概率之和趋于 $`\log2`$ 且平方和趋零（直接展开概率母函数）。取整数 $`j>2/\epsilon`$，至少 $`j`$ 次命中的模型概率有正极限，真实概率为零。因此连指示向量也必须有 $`u_y\to\infty`$。这包括 $`y=\exp(c\log x/\log\log x)`$ 的每个固定 $`c>0`$，以及更大的次幂尺度 $`x^{o(1)}`$。

**分布函数误差。** 取 $`u_y=K\log\lambda`$，固定 $`K`$ 使 (4.8) 为 $`O(\lambda^{-1})`$。模型中无论取 $`Z_q`$ 还是 $`{\mathbf{1}}_{Z_q>0}`$，独立和的均值、方差都是 $`\log\log y+O_a(1)`$，三阶中心绝对矩之和 $`O_a(\lambda)`$。这由奇素数的几何尾给出，对每个 $`q`$ 的前两阶原点矩均为 $`h_q+O(q^{-2})`$，三阶为 $`O(1/q)`$。Berry–Esseen 不等式给出标准化误差 $`O_a(\lambda^{-1/2})`$。由 (4.5) 中适用于任意截点的确定性截尾界、$`\log\log y=\lambda-\log u_y`$ 和正态分布函数对平移、在 1 附近的缩放的一致 Lipschitz 界，(4.7) 左侧与 $`\Phi`$ 的一致距离为

```math
O_a\big((1+\log\lambda)/\sqrt\lambda\big). \tag{4.10}
```

这一步用了模型逼近，并非由有限个中心矩自动推出。

#### 4.5 全均值常数的缺项与分布水平门槛

任取固定 $`0<\eta<1/8`$。由 (4.1)–(4.2)，**恒有**

```math
\begin{aligned}
 \mathbb E_x\omega(n)&=\lambda+M+c_{\mathrm{loc}}(a)+\Delta_\eta(x)+o(1),\\
 \Delta_\eta(x)&=\sum_{x^\eta<q\le X}\mathbb P_x(q\mid n)-\log(1/\eta).

\end{aligned} \tag{4.12}
```

所以 $`\mathbb E_x\omega(n)=\lambda+O_a(1)`$。要以 $`c_{\mathrm{loc}}(a)`$ 作为所求 $`c_{\mathrm{FI}}(a)`$，**充要条件**是 $`\Delta_\eta(x)=o(1)`$，对一个这样的 $`\eta`$ 成立即对所有成立。即使只要求某个未指定的常数，也要证明 $`\Delta_\eta(x)`$ 收敛。由固定幂截尾只能直接得到 $`O_\eta(1)`$ 的界。其带 $`\log q`$ 的和可用 $`\log n`$ 分解约束，但不能据此删去 $`\log q`$。当 $`q>\sqrt X`$ 时已经在问大素因子出现的比例。此缺口同样影响 $`\Omega`$ 的全均值，二者之差已由 (4.6) 确定。

**可核验的上下界与一个充分输入。** 令 $`T_\eta=\sum_{x^\eta<q\le X}\mathbb P_x(q\mid n)`$。因为 $`n<x/L^4`$ 的概率 $`O_a(L^{-2})`$，故 $`\mathbb E\log n=L+o(L)`$。对 (4.6) 的级数每项多乘 $`\log q`$，主级数仍收敛，两个尾误差仍趋零，故 $`\mathbb E\log(n/\operatorname{rad}n)=O_a(1)`$。利用 (4.1) 对小素数求和得

```math
\sum_{q>x^\eta}\log q\,\mathbb P_x(q\mid n)=(1-\eta)L+o(L),\qquad
 1-\eta+o(1)\le T_\eta\le(1-\eta)/\eta+o(1).
```

若能对每个固定 $`\beta<1`$ 把 (4.1) 的一次素数模总绝对误差 $`o(1)`$ 延到 $`x^\beta`$，同一计算给 $`T_\beta\le(1-\beta)/\beta+o(1)`$，同时 $`T_\eta-T_\beta=\log(\beta/\eta)+o(1)`$。让 $`\beta\uparrow1`$ 即证所求常数。这只是明确的充分输入，远强于本文使用的 (0.1)。

**小模整除数据的反例。** 令 $`D=x^{1/8}`$，取样本的 $`D`$-光滑部分 $`d=\prod_{q\le D}q^{\nu_q(n)}`$。有

```math
\mathbb E_x\log d=(1/8+o(1))L.
```

事实上，对任意固定 $`1/12<\eta<1/8`$，一次幂至 $`x^\eta`$ 由 Mertens 与 (4.1) 给 $`\eta L+O_a(1)`$。其余一次幂用第 6.1 节 (5.5) 的全区间上界，贡献至多
$`O_a(\sum_{x^\eta<q\le D}\log q/q)=O_a((1/8-\eta)L+1)`$，常数与 $`\eta`$ 无关。高次幂已由上段控制。最后令 $`\eta\uparrow1/8`$，并未假设 BV 的端点。由 Markov，$`d\le x^{1/3}`$ 的概率至少 $`5/8-o(1)`$。

在这些样本上分别把 $`n`$ 替换为 $`dQ`$ 与 $`dQ_1Q_2`$，令 $`Q\in(0.7x/d,0.8x/d)`$，$`Q_i`$ 是 $`(0.84\sqrt{x/d},0.88\sqrt{x/d})`$ 内不同素数。由素数定理可选且都大于 $`D`$，其余样本不变。两种模型保留每个 $`q\le D`$ 的**全部赋值**和每个 $`r\le D`$ 的整除事件，大小仍不超过 $`X`$，但 $`\omega`$ 均值相差至少 $`5/8-o(1)`$。它们没有保留 FI 表示或所有其他剩余类。因此这个反例精确否决了只从小模整除统计计算常数的推理，未否决真实 FI 素数的常数猜想。

## 7　哪些结论还不能推出

### 7.1　平方线与零平面

回到开篇的图。对角型有一整族平行线，坐标权移到第一次 CS 的外侧后，内侧对所有整数 $`\ell`$ 求和。每个格点恰属一条线，故 (4.4) 中出现整张二维环面。下面两个变化会破坏这一步。

**平方线。** 对 Friedlander–Iwaniec 型 $`a^2+b^4`$，实部须等于 $`b^2`$。在长度 $`AB\asymp\sqrt X`$ 的线标号中只剩约 $`(AB)^{1/2}`$ 个。把受限平方和扩至全体线会多付比例 $`X^{1/4}`$，于是对角约束变成 $`\alpha>3/4+\theta`$，与可用的 $`3/4`$ 型除数范围没有开交集。更具体地，若长短两边都取高斯自旋符号，乘积律在互素、本原且同余 1 模 8 的支撑上带一个 Jacobi 因子 $`(\Re(wz)/Nw)`$。一旦 $`\Re(wz)=b^2`$ 且 $`(b,Nw)=1`$，此因子恒为 1。即使全空间的加法 Fourier 和很小，沿所选纤维仍可同号。由全空间二范数直接恢复平方线比例的做法在此失去依据。

**零平面。** 在 $`x^3+2y^3`$ 的乘法格中，$`\sqrt[3]{2}`$ 的二次幂系数必须等于零。给定一个因子，另一个因子满足单个线性方程 $`a\cdot w=0`$。取模类后若平面标号为 $`m_\gamma`$，Parseval 中保留下来的是

```math
\left\lvert\int_{\mathbb T} f_{\gamma,q}(\tau+sw)e(-m_\gamma s)\,ds\right\rvert^2.
```

补全所有标号会多付 $`AB/R\asymp X^{1/3}/R`$。还有一个检验可以只用计数完成。设短因子范数为 $`X^\beta`$ 量级，$`\beta<1/3`$。在长因子的全部 $`X^{1-\beta}`$ 个范数位置中，真正参与零平面乘积的值至多 $`O_\epsilon(X^{2/3+\epsilon})`$，因为有 $`O(X^{2/3})`$ 个目标，每个只有除数个拆法。在这些位置把 $`\mu`$ 换成 $`\lvert\mu\rvert`$，逐点模不变，平滑有界的全空间 Fourier 检验只改变幂小比例（理想重数为除数阶，取单位基本域）。受限和却丢掉了全部 Möbius 符号。这是对由全空间低频信息强迫稀疏限制消去的反例。它不否定三次型本身的分布猜想。

### 7.2　Maynard–Tao 权的一阶矩

素数定理与定理 A 给出 $`\pi_F(x)/\pi(x)\sim\kappa_0/\log x`$。看这个对数怎样进入筛权。

取固定容许组 $`\mathcal H=\{h_1,\ldots,h_k\}`$ 和固定预筛模数 $`W`$，包含 8 及各差的素因子。固定一个使所有移位与 $`W`$ 互素的模类。取标准光滑 Maynard 权，其参数为 $`R=x^\xi,\ 2\xi<1/8`$。具体取非零实光滑函数 $`F`$ 支撑在正单纯形，令

```math
w_n=\left(\sum_{\substack{r_1\cdots r_k\le R\\ (r_1\cdots r_k,W)=1}}
 \mu^2(r_1\cdots r_k)F\left(\frac{\log r_1}{\log R},\ldots,\frac{\log r_k}{\log R}\right)
 \prod_{i=1}^k\prod_{r\mid r_i,\ r\ {\rm prime}}\frac{1-r\mathbf{1}_{r\mid n+h_i}}{r-1}\right)^2.
```

以 $`S_1`$ 记该类中 $`x<n\le2x`$ 的权总和，$`S_{2,m}`$ 记第 $`m`$ 个位置另限 FI 素数的和。展开权的平方，联合模数至多 $`WR^2`$，各模的重数和系数至多固定次除数幂乘对数幂，故定理 A 支付误差。主项在每个 $`r\nmid W`$ 上，命中指定的另一位置的概率由普通素数的 $`1/(r-1)`$ 换成 $`G(r,c)=1/(r-1)+O(r^{-2})`$。检测位置仍禁止命中。为看清局部修正，取标准基 $`Y_i=(1-r\mathbf{1}_{r\mid n+h_i})/(r-1)`$。在未检测位置，$`\mathbb E Y_i=O(r^{-2})`$，$`\mathbb E Y_i^2=1/r+O(r^{-2})`$，不同位置交项为 $`O(r^{-2})`$。检测位置 $`Y_m=1/(r-1)`$。因此与标准对角化相同，抽出每个未检测位置一个调和因子和检测位置两个调和因子，余积绝对收敛。对固定光滑权逐变量部分求和，得到

```math
S_1\asymp x(\log R)^k,\qquad S_{2,m}\ll \frac{x}{L^2}(\log R)^{k+1}.
```

故加权命中数的期望为 $`O_{k,W,\mathcal H}(1/L)`$，达不到强迫两次命中的 1。若只知边际且总和不到 1，在单位区间上把各事件排成互不相交的区间即可。又若先限制环境为 FI 素数，要检验另一个普通素数位置，连模 1 的主项就需要新的配对信息。

### 7.3　可以同时筛出的多项殆素数

称 $`\Omega(n)\le r,\ n\ge1`$ 为 $`P_r`$。固定不同非零移位 $`h_1,\ldots,h_k`$，假定 $`\{0,h_1,\ldots,h_k\}`$ 容许。则各 $`h_i`$ 为偶数。存在显式 $`r(k)`$ 使

```math
\#\{x/2<p\le x:\ p\in\mathcal P_{\mathrm{FI}},\quad
                  p+h_i=P_{r(k)}\ (1\le i\le k)\}
                 \gg_{\mathcal H} x/L^{k+2}. \tag{6.5}
```

这里等式记号表示属于该集合。可取 $`r(k)=10(64k+6)`$，不作常数优化。第 6.2 节给出单移位时更好的常数。

取固定预筛模数 $`W`$，包含 8、所有移位及非零差的素因子和足够多的小素数。逐奇素数由容许性选一个避开零与全部负移位的单位类，模 8 选 5。CRT 和第 0 节给正质量。对 $`r\nmid W`$ 筛掉 $`r\mid\prod_i(p+h_i)`$，局部概率

```math
h(r)=\sum_i G(r,-h_i)=k/r+O_k(r^{-2})<1/2 .
```

对平方自由 $`d`$ 至多有 $`k^{\omega(d)}`$ 个类，CRT 和 (0.1) 给维数 $`k`$、水平 $`x^{1/10}`$。令 $`z=x^{1/r(k)}`$。下面给出一个直接的下筛以固定参数。将 $`r\le z,\ r\nmid W`$ 按 $`z^{2^{-j-1}}<r\le z^{2^{-j}},\ j=0,1,\ldots`$ 分组，忽略空组。每组 $`h(r)`$ 之和至多 $`2k`$，这是 Mertens 和在增大固定预筛后的一致界，最后被截的组只会缩短。令 $`U_j,L_j`$ 分别为该组排除事件的偶数、奇数阶 Bonferroni 截断，阶数 $`b_j=32k+2j`$ 和 $`b_j+1`$。则 $`U_j\ge I_j\ge L_j`$，其中 $`I_j`$ 为通过组筛的指示，且 $`U_j\ge0`$。逐项裂差得到下界

```math
\prod I_j\ \ge\ \prod U_j-\sum_j(U_j-L_j)\prod_{i\ne j} U_i .
```

每项支撑 $`d\le z^{\sum_j(b_j+1)2^{-j}}=z^{64k+6}=x^{1/10}`$，每个模数的系数绝对值至多 1（有一次超出偶数阶的组唯一）。在独立主项模型中，$`\mathbb E U_j\ge\prod(1-h(r))\ge e^{-4k}`$，而
$`\mathbb E(U_j-L_j)\le(2ek/(b_j+1))^{b_j+1}\le4^{-b_j-1}`$。
故相对扣除总和 $`\le e^{4k}\sum_{j\ge0}4^{-b_j-1}<1/2`$。独立主项至少 $`\frac12 V(z)\gg_{\mathcal H}L^{-k}`$，加权余项可忽略。这给出 (6.5)，因为 $`p+h_i\le x+O_{\mathcal H}(1)<z^{r(k)+1}`$。该结论可取任意固定 $`k`$，例如让移位为 $`1,\ldots,k`$ 各乘 $`\prod_{r\le k+1}r`$ 即容许。

### 7.4　反模型的作用范围

| 已保留的资料 | 仍能怎样改变结论 | 确切边界 |
|---|---|---|
| 第 6.2 节的整除统计与大小 | 偶 Liouville 层外乘七个大素数 | 无法强迫八殆素数，射线类换筛另用坐标 |
| 第 6.1 节的全部小模边际 | 改变三次分裂域中偶置换的分配 | 原根正比例不自动确定密度常数 |
| 第 6.5 节的全部小素数赋值 | 大余因子取一个或两个素数 | 重数差的常数可算，全均值的常数仍缺一项 |
| 第 7.2 节的一阶命中率 | 把事件排成不交区间 | 不能推出两次命中 |
| 第 6.4 节的上下筛包络 | 包络内没有误差符号 | 仅有估计缺口，尚无对应全数据反例 |

前四行均有具体模型，称为 Type A。最后一行是 Type B。尤其逐个偶数的 $`N-p=P_6`$ 没有给出第二个素数。若两项都要求 FI，则和还必须为 $`2\bmod4`$，差必须为 $`0\bmod4`$，这些必要条件也不提供存在性。

### 7.5　外部输入及使用位置

| 输入 | 实际使用的形式 | 使用处 |
|---|---|---|
| Dirichlet GRH，grh-lean | 本原 Dirichlet 函数的非平凡零点实部为一半，含 Riemann zeta 情形。由显式公式处理诱导特征 | 第 2、4 节 Perron 和坐标素数，第 6.2 节 Liouville 模型 |
| Dedekind ERH，2026 年 12 月，[定理及核验记录](https://math.mit.edu/~drew/erh/) | 对每个所用数域的 Dedekind zeta 非平凡零点取实部一半，包括随参数变化的射线类域和分裂域 | 第 1、4 节有限阶因子，第 6.1、6.2 节素理想计数 |
| Hecke 函数与类域论 | 解析延拓、函数方程、有限阶射线类分解、Hadamard 乘积、Stirling、凸性、单位高度零点数及导子判别式公式 | 第 1.3、4.4 节和式 (1.11) |
| 有效 Chebotarev 与素理想定理 | 一般共轭类的判别式误差，完全分裂时按扩张次数除回 | 第 6.1 节式 (5.2)、(5.8) 及分裂反模型 |
| 初等解析与 Fourier 分析 | Perron、Poisson、Mellin 反演、Parseval、Borel–Carathéodory、三圆定理、Mertens 及固定模素数定理 | 第 1 至 6 节 |
| 二次整环与格 | 可逆理想的局部自由性、素于导子时的延拓收缩、Smith 标准形、Minkowski 平面定理 | 第 4 节及第 6.4 节对偶格 |
| Weil 界及素幂 Kloosterman 界 | 非平方多项式二次特征和、素数模 Kloosterman 和、合数模 Weil–Salié 界 | 第 5 节 (G1)、(E1)，第 6.1、6.4 节 |
| 筛法 | 固定维基本引理、Jurkat–Richert 线性筛、Greaves 充分判据，Selberg 平方权在文内推导 | 第 6.1 至 6.4 节和第 7.3 节 |
| 概率与矩 | Hoeffding、Berry–Esseen、高斯矩确定性，Granville–Soundararajan 矩在文内复算 | 第 6.1、6.5 节 |

分布部分的文献起点是 [Fouvry–Iwaniec 的 Gaussian primes](https://doi.org/10.4064/aa-79-3-249-287)、[Grimmelt 的同余公式](https://arxiv.org/pdf/1809.10008) 和 [Lam–Schindler–Xiao 的二元型工作](https://arxiv.org/pdf/1809.10755)。本文所需的幂大模数平均在第 1 至 5 节推导。各输入的使用范围以表中所列为准。

### 7.6　有限确定性复算

在本工具目录运行 [scripts/verify.py](scripts/verify.py)，完整输出对照 [scripts/verify.log](scripts/verify.log)。下面保留日志原来的 C 编号，正文将原根放在最前面，故这两套序号有一次循环移位。

| 日志模块 | 脚本入口 | 对应推导与核验点 |
|---|---|---|
| MODULE 1 | `factorizations` | 第 2.2、4.2 节。三个判别参数 1、5、12 分别查 16292、965、228 个有序分解，参数为 5 时非主类出现 376 次。另验六个素数幂反例 |
| MODULE 2 | `lines`、`local`、`spacing` | 第 1 至 4 节。守恒、裁切、交换、Parseval、相干簇、非单位、退化投影及 Pell 对。模 125、分母 25 的满簇比值为五分之一，严格同组为 24/125 |
| MODULE 3 | `geometry`、`operator`、`lp` | 第 3.4、5 节。28 个临界三角形、五列行列式、四分母、算子幂迭代、(E1)、(G1) 和严格内部参数 13/100 |
| MODULE 4 | `constants`、`sieve_dde`、`subgroup` | C1 对应 6.2，C2 对应 6.3，C3 对应 6.4，C4 对应 6.5，C5 对应 6.1。换筛上和 6.384790663，计数系数 5.275404469，因子区间比值 0.2593404208 与 8.5905402927 |
| MODULE 5 | `weighted`、`audit`、`live` | 第 0、3、4 节。双权样本与不同素数。在 $`2^{22}`$ 处，49813 个不同 FI 素数加 58 个重叠给出 49871 个正象限表示 |
| MODULE 6 | `almost`、`shifted`、`kubilius`、`artin` | 第 6 节。在 $`2^{22}`$ 处，2 为原根的有 20465 个。另取模 8 为 5 且商为平方自由六殆素数、最小素因子大于 300 的子族，得到 4975/4977 |

复算命令如下，第二行无输出表示字节相同。

```bash
python3 scripts/verify.py > /tmp/fi-tool12-replay.log
cmp /tmp/fi-tool12-replay.log scripts/verify.log
```

读表时有三个区别。算子幂迭代给有限矩阵上的估值，统一指数由 (E1) 的专化和两次开方给出。模数上限的取整与 32 点网格是有限实验参数，连续上限由第 3.8 节夹逼。C2 的实验阈值 0.3437 高于推论 3 的 0.34367，C5 的预测列及截到 200000 的乘积也只供比较。任何一列有限样本都不承担极限论证。
