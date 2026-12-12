# 从一个中等素因子到两条局部极限定理

**OurGoldbachProofs · 2026 年 12 月 · 独立纸笔推理手稿**

## 1　第一直觉与核心破局画面

把纸分成两栏。左栏写 $n+h=pm$，右栏写 $n'+h=p'm$。如果在同一个余因子 $m$ 上做一次平方，两栏间就有

$$
p'(n+h)=p(n'+h),\qquad p'n-pn'=(p-p')h .
$$

只要 $p\ne p'$ 且 $h\ne0$，右端就不为零。这样才能用尖形式移位卷积。若一开始对 $\lambda(n)$ 取绝对值，这个机会便丢了。反过来，若 $n+h$ 本身是接近上限的素数，乘法性容许我们逐个指定相位。每个素数贡献 $|\lambda(p-h)|$，预期有 $X/\log X$ 个位置，平均绝对值尺度是 $(\log X)^{a-1}$。相乘给出 $X(\log X)^{a-2}$。难点在于第二个平均是在移位素数上，不能靠整数平均直接替代。第 6 节将通过正模型真正构造这份质量。

### 记号和目标

一律取充分大的 $X$，记 $L=\log X,\ y=\log L,\ e(t)=\exp(2\pi i t)$。乘法性只要求互素时成立，权可随 $X$ 变化。所有算术自变量须为正。全纯部分固定首项为 1 的尖新形式 $\phi$，整权 $\kappa\ge2$，任意级 $N$、任意特征 $\varepsilon$。令

$$
\lambda(n)=a_\phi(n)n^{-(\kappa-1)/2},\qquad F(n)=|\lambda(n)|,\qquad
a=\begin{cases}8/(3\pi)&\text{非 CM},\\2/\pi&\text{CM}.\end{cases}
$$

这里必须排除权一。后面的非 CM 对称幂输入要求正则代数权，CM 所用的无穷型也要非零。星号素数和删去 $p\mid N$。对每个特征值 $v$ 固定一个平方根 $\zeta(v)$，定义 $2\cos\theta_p=\lambda(p)/\zeta(\varepsilon(p))$，$0\le\theta_p\le\pi$。若逐素数任意翻转符号，甚至可以把所有角度塞进半个区间。

**A**　固定 $B\ge0,C\ge1,\eta>0$。对任意区间 $I\subset[1,X]$、整数 $0<|h|\le X,\ 1\le\ell\le L^B$、任意 $b\bmod\ell$ 及乘法函数 $|g|\le d_C$，有

$$
S(g)=\sum_{\substack{n\in I,\ n+h>0\\ n\equiv b\bmod\ell}}\lambda(n)g(n+h)
\ll_{\phi,B,C,\eta} R,\qquad R=\frac X\ell L^{a-2+\eta}.
$$

不要求 $b$ 或 $b+h$ 为单位。$d_C(p^j)=\binom{C+j-1}{j}$，作上界可以先把 $C$ 向上取整。固定零权 Hecke–Maass 尖新形式在同样范围得 $XL^{-1+\eta}$，没有声称 $1/\ell$ 增益。把 $X$ 换成 $\max(1,c)X$ 即可容许 $|h|\le cX$，常数依赖固定的 $c$。第 6 节给出 $h=-2,\ell=1$ 在 $|g|\le1$ 类的下界 $XL^{a-2}/y^2$。这里的最优性专指对数幂。

**B** 比较固定非零移位的素数与筛模型。**C1** 把完整的 $\Omega(p+h)$ 和 $\theta_p$ 放在一起，允许少数例外位移。**C2** 保留每个指定位移，只计小素因子。后面会分别写出归一化和误差，三者不能互换。

## 2　先把素数和整数上的量分开

### 2.1　素数均值

Deligne 界和新形式坏因子公式给 $F(p^j)\le j+1$。好处是两个单位根的 $j$ 次完全齐次多项式，坏处至多一个模不超过 1 的局部根。故 $F\le d_2$。好素数还满足

$$
\lambda(pm)=\lambda(p)\lambda(m)-\varepsilon(p)1_{p\mid m}\lambda(m/p).
$$

第二项仅在整除时取。若在 Hecke 一侧拆因子，漏掉特征就会出错。

非 CM 用 Newton–Thorne II 定理 A 和 Thorner 定理 2.1(1)。在每个固定的特征值纤维上角度服从 $d\mu(t)=(2/\pi)\sin^2t\,dt$。Thorner 的误差含指数 $2/(2+y_\pi)$，一般只能按 $y_\pi\le2$ 算。于是相对区间误差可取

$$
E(t)=\sqrt{\log\log(3t)}\,(\log t)^{-1/4}.
$$

对 $|2\cos u|$ 的水平集积分，期望为 $(8/\pi)\int_0^{\pi/2}\cos u\sin^2u\,du=8/(3\pi)$。$|2\cos u|<\rho$ 的弧长为 $O(\rho)$。各纤维的个数固定，合并后误差仍为 $O_\phi(E(t))$。

CM 设诱导字符为单位化的 $\psi$，共轭为 $c$，域判别式为 $\Delta_K$。好惰性素数处为零。分裂处

$$
F(p)=|1+\xi(\mathfrak p)|,\qquad \xi=\psi/\psi^c .
$$

角频率为 $\pm2(\kappa-1)$，可用 Arias-de-Reyna、Inam、Wiese 定理 3.2.3(a) 的素理想圆周分布，弧计数误差 $O_\phi(t\exp(-c_\phi\sqrt{\log t}))$。删掉 $O(\sqrt t)$ 个二次素理想和有限坏处。两个共轭理想给同一绝对值，计数除二。固定模的素数定理给 $\pi_K(t)\sim\pi(t)$ 且同样有指数型余项。故总均值为

$$
\frac12\frac1{2\pi}\int_{-\pi}^{\pi}|1+e^{iu}|\,du=\frac2\pi .
$$

这一步保留了任意特征。两种情况下，$0<\rho\le1$ 时 $F(p)<\rho$ 的好素数至多 $O_\phi(\pi(t)(\rho+E(t)))$ 个，CM 只在分裂素数中计，包含恰为零的情形。

令 $A(t)=\sum_{p\le t}F(p)=a\pi(t)+O_\phi(\pi(t)E(t))$。算 $A(t)/t+\int_2^t A(u)du/u^2$，因 $\int_3^\infty E(u)du/(u\log u)<\infty$，得

$$
\sum_{p\le t}\frac{F(p)}p=a\log\log t+c_1+o(1). \tag{1}
$$

再分部有 $\sum_{p\le t}F(p)\log p\sim at$。Wirsing 非负均值定理给 $\sum_{n\le X}F(n)\sim c_\phi XL^{a-1}$，其中 $c_\phi>0$。确实 $j+1\ll(3/2)^j$，高素幂的 $\sum_{p,j\ge2}F(p^j)j\log p/p^j$ 收敛，均值定理中欧拉积的对数与 (1) 相差一个收敛修正。

### 2.2　素数角度的第 m 次矩

写 $U_m(\cos t)=\sin((m+1)t)/\sin t$，端点连续延拓。好素数的两根记 $\alpha,\beta$。$\mathrm{Sym}^m$ 的根是 $\alpha^{m-j}\beta^j$，$0\le j\le m$。其和等于 $\zeta(\varepsilon(p))^m U_m(\cos\theta_p)$。在 $p^r$ 处要取这 $m+1$ 个根的 $r$ 次完全齐次多项式。例如平凡特征下 $x=\lambda(p)$ 时

$$
\lambda_{\mathrm{Sym}^2}(p^2)=\alpha^4+\beta^4+\alpha^2+\beta^2+2=x^4-3x^2+2,
\qquad U_2(\lambda(p^2)/2)=x^4-2x^2 .
$$

取两个不同的 $F(p)>3/2$ 的素数，乘积处甚至有 $F>2$。另一方面 (1) 后的整数均值和 Markov 不等式说明 $F(n)$ 按整数抽样依概率趋零。固定非 CM、$m\ge1$ 的整数对称幂系数有 $d_{m+1}$ 控制，由有界变差、同一素数均值算法以及下述 Shiu 界得绝对值总和 $\ll_{\phi,m}XL^{a_m-1}$，其中 $a_m=\int |U_m|d\mu<1$。严格不等式来自正弦正交给 $\int U_m^2d\mu=1$ 且 $|U_m|$ 非常数。这个整数估计不能直接给素数角度消去。

非 CM 时以下强度足够。对 $1\le m\le y^2,\ q\le\exp(L^{1/3}),\ (r,q)=1,\ \sqrt X\le T\le X$，

$$
\sum_{\substack{p\le T\\p\equiv r\bmod q}}^*(\log p)U_m(\cos\theta_p)
\ll_\phi T\exp(-c_\phi\sqrt L/y^2). \tag{2}
$$

在特征像的有限群上把 $v\mapsto\zeta(v)^{-m}$ 展成角色，系数模至多 1。与模 $q$ 的正交角色相乘，诱导到本原字符后导子至多 $Nq$，删去有关素数只损失 $O((m+1)\log(2Nq))$，正交平均抵消角色个数。Hoffstein–Ramakrishnan 定理 C(3) 排除标准 GL(2) 尖表示的例外零，次数增长时要用 Thorner 定理 1.1、式 (5.1)，将高度并入扭，标准对称幂扭无零宽度至少为

$$
c_\phi/[m^2\{m^2\log(2m)+\log(q(3+|\tau|))\}] .
$$

实际直接取其命题 6.2，次数 $(m,0)$，辅助非 CM 形式从满级权 12、16 中取权不同的一个，故不扭等价。固定导子积后，$X^{1/4}\le u\le X$ 的无权素数和至多

$$
u\{m^4\log(2Nqmu)\}^6
\exp\left(-\frac{c_\phi\log u}{m^4\log(2Nqm)+m\sqrt{\log u}}\right)
$$

乘固定常数。分母 $\ll y^8L^{1/3}+y^2\sqrt L\ll y^2\sqrt L$，缩小 $c_\phi$ 吸收多项式。$X^{1/4}$ 以下平凡处理，分部插入对数即 (2)。同次数张量积抽出的 GL(1) 因子不能套这个无零结论。


## 3　纸上备用的三个估计

**除数矩。** 对整数 $C,j\ge1$，有 $d_C^j\le d_{C^j}$。在 $p^k$ 上，把每个弱分拆写成一行长 $k$ 的排序符号串，$j$ 行叠起来按列统计 $C^j$ 种符号组的个数。边际计数恢复各行，所以是单射。对有序乘积分解最后一个变量直接计数，其余取调和和，得

$$
\sum_{n\le3X}d_C(n)^j\ll XL^{C^j-1}.
$$

Shiu 定理的全长情形给 $0\le f\le d_j$ 乘法时

$$
\sum_{n\le T}f(n)\ll_j (T/\log T)\exp\left(\sum_{p\le T}f(p)/p\right). \tag{3}
$$

局部 $d_j(p^k)\le j^k$，全局 $d_j(n)\ll_{j,\epsilon}n^\epsilon$，删掉若干素数不影响这些假设。

**筛基本引理。** 以下使用 Friedlander–Iwaniec 的固定维基本引理。给非负母集，平方自由 $d$ 所有坏事件交集质量为 $A g(d)+r_d$，$g$ 乘法，$0\le g(p)<1$。若任意 $2\le u\le v$ 有 $\prod_{u\le p\le v}(1-g(p))^{-1}\ll(\log v/\log u)^\nu$，则筛至 $z$、水平 $D_*\ge z^s$ 时，取充分大固定 $s$，上下界分别为 $A\prod_{p\le z}(1-g(p))$ 的两个正常数倍，加减 $O(\sum_{d\le D_*}|r_d|)$。只求和于所用素数的平方自由积。下文 $g(p)=\nu/p+O(p^{-1-c})$，$\nu=1,2$，Mertens 保证乘积条件，删素数只让这个上界更好。

**Rankin–Selberg 二矩及四矩。** 此段 $\pi$ 表示固定自守表示。全纯取 $\vartheta=0$，Maass 用 Blomer–Brumley 定理 1 的全处 Kim–Sarnak 界 $\vartheta=7/64$，即 $|\lambda(p^j)|\le(j+1)p^{j\vartheta}$。设 $\Phi$ 在 $[0,\infty)$ 光滑紧支撑且在零附近常值，$D_p(s)=\sum_{j\ge0}|\lambda(p^j)|^2p^{-js}$。若 $d$ 平方自由，$(d,N)=(b,d)=1$，则

$$
\sum_{n\equiv b\bmod d}|\lambda(n)|^2\Phi(n/X)
=c_\pi X\left(\int_0^\infty\Phi\right)
\prod_{p\mid d}\frac{D_p(1)^{-1}}{p-1}
+O_{\pi,\Phi}(X^{3/4}d^{A_\pi}). \tag{4}
$$

逐步验算如下。

1. 把等差类展开为 $\varphi(d)^{-1}\sum_\chi\overline{\chi(b)}\chi(n)$。令 $\chi^*$ 诱导 $\chi$。在 $p\nmid dN$ 处，置 $t=\chi^*(p)p^{-s}$，将 $(\alpha^{j+1}-\beta^{j+1})/(\alpha-\beta)$ 取绝对值平方再逐项求几何和。由于 $|\alpha\beta|=1$，得到 $(1-t^2)/\prod_{u,v\in\{\alpha,\beta\}}(1-u\bar vt)$，重根取极限。故全局从 $L(s,\pi\times(\widetilde\pi\otimes\chi^*))/L(2s,(\chi^*)^2)$ 出发。
2. 去掉 $dN$ 处局部商，在 $p\mid N$ 处补回真实扭曲级数。$\Re s\ge3/4$ 时分母逆绝对收敛，删分子是有界局部多项式，坏处补项由 $2\vartheta<3/4$ 收敛。局部总代价 $d^{O_\pi(1)}$。固定 $\pi$ 时扭曲导子为 $d$ 的多项式量级，Rankin–Selberg 凸性给竖条上离极点的多项式界。
3. 极点须有自扭，若容许纯虚范数扭，比较中心特征先排除非零高度。非平凡 $\chi^*$ 在某个 $p\mid d$ 分歧，该处 $\pi$ 不分歧，扭后不可能同构。故即使二面体表示也只剩主角色。未删处的留数为正，主角色删去 $p\mid d$ 的 $D_p(1)$，再除 $\varphi(d)$ 正得 (4)。
4. Mellin 逆变换从 2 移至 $3/4$。对 $\int\Phi(t)t^{s-1}dt$ 反复分部，零端因 $\Re s>0$ 无边界，故竖向快速衰减，角色平均无额外损失。取 $d=1$ 的非负上盖得到 $\sum_{n\le3X}|\lambda(n)|^2\ll_\pi X$。
5. 四矩取 $\sigma=1+1/L$。Gelbart–Jacquet 伴随提升 $\Pi=\mathrm{Sym}^2\pi\otimes\bar\varepsilon$ 可为等压和。好处 $|\lambda(p)|^2=1+\lambda_\Pi(p)$，故 $|\lambda(p)|^4\le2+2|\lambda_\Pi(p)|^2$。$\sum_{p\nmid N}|\lambda_\Pi(p)|^2p^{-\sigma}$ 不超过删坏处的 $\log L(\sigma,\Pi\times\widetilde\Pi)$，因其余各次幂的对数系数为迹的绝对平方除次数。逐对分量至多有限阶极，故为 $O_\pi(\log L)$。高幂尾每个素数 $\ll p^{-2(1-4\vartheta)}$，指数 $9/8>1$。坏因子有限。取欧拉积再乘 $(3X)^\sigma$ 得 $\sum_{n\le3X}|\lambda(n)|^4\ll XL^{O_\pi(1)}$。

## 4　有标记部分怎样得到任意对数节约

先取 $H>B+5$，再取 $J$，最后取 $D$。写

$$
w=L^D,\quad z=\exp(L/y^2),\quad
\mathcal Q=\{p:w<p\le z\},\quad r(t)=\#\{p\in\mathcal Q:p\mid t\},\quad E=\{t:r(t)=0\}.
$$

这里 $\log z=L^{1-o(1)}$ 足够筛，$z=X^{o(1)}$ 又足够短，能吸收卷积的放大代价。

**端点。** 任删 $M$ 个合法点，由两次四矩及 Hölder，总损失 $\ll M^{1/2}X^{1/2}L^{K_1}$。先把区间和 $n+h>0$ 相交，再用内支撑光滑函数 $W$ 代替，边缘各宽 $XL^{-J}$，$0\le W\le1$，内部为 1，$W^{(i)}\ll_i(L^J/X)^i$。过短直接删。取 $J>2(H+K_1+1)$。

**拆标记。** 对 $t=n+h$ 用

$$
g(t)1_{r(t)>0}\longrightarrow
\sum_{\substack{pm=t\\p\in\mathcal Q}}\frac{g(p)g(m)}{1+r(m)} .
$$

没有标记素数平方整除时，每项 $g(t)/r(t)$，空和为零。一般 $1+r(t/p)\ge r(t)$ 且 $d_C(t/p)\le d_C(t)$，右侧至多 $C d_C(t)$。平方例外点数 $\le\sum_{p>w}2X/p^2\ll X/w$，故再要 $D>2(H+K_1+1)$。

**先平方再放开等差类。** 按 $P<p\le2P$ 和 $p\equiv c\bmod\ell$ 分块，从 $P=w$ 起。取 $D>B+2$，则 $c$ 可逆，$m\equiv (b+h)c^{-1}\bmod\ell$。对 $m$ 用 Cauchy，第一因子用 $m\le2X/P$ 的除数二矩，第二因子是非负平方才可放掉同余。每块平方至多

$$
\ll (X/P)L^{O_C(1)}
\sum_{m\ge1}\left|\sum_{p\ \text{在块内}}g(p)\lambda(pm-h)W(pm-h)\right|^2.
$$

对角固定 $p$ 有 $O(X/P)$ 个不同自变量，四矩开方给 $XL^{O(1)}/\sqrt P$，再乘 $O(P)$。非对角写 $u=pm-h,v=p'm-h$，则 $p'u-pv=(p-p')h\ne0$。反向由 $p'(u+h)=p(v+h)$ 和 $(p,p')=1$ 知 $(u+h)/p=(v+h)/p'$ 是整数，支撑保证严格为正。故无额外 $m$ 条件。交换变量使位移为正，对应一侧取共轭新形式。

**勘误后的手算。** Harcos 定理 1 在 $(a',b')=1$、$a'u-b'v=H'>0$ 上对权 $f(a'u,b'v)$ 给

$$
\ll M^{11/10}(a'b')^{1/10}(U+V)^{1/10}(UV)^{2/5+\epsilon},
$$

条件是 $x^it^j|\partial_x^i\partial_t^jf|\ll_{i,j} M^{i+j}/[(1+x/U)(1+t/V)]$。2023 年勘误把原来的负 $1/10$ 改为正 $1/10$。代入 $a'=p',b'=p,U=V=2PX,\ f=W(x/p')\overline{W(t/p)}$。支撑上 $x/p',t/p\le X$，故 $M=L^J$。一对代价为 $L^{11J/10}P^{1/5}(PX)^{9/10+2\epsilon}$。乘 $P^2$ 对数和前因子 $X/P$，加对角，得

$$
L^{K_2}\{X^2P^{-1/2}+X^{19/10+2\epsilon}P^{21/10+2\epsilon}\}.
$$

$K_2$ 与 $D$ 无关。取 $\epsilon=1/100$，第二项最终 $\le X^{1.96}$，第一项开方省 $P^{1/4}$。共 $O(L\ell)$ 块，所以再令 $D/4>H+K_2/2+B+2$ 即得总和 $O(XL^{-H})$。


## 5　无标记部分为什么要筛两次

先按 (3) 估 $d_{C^j}1_E$。留下的素数倒数和仅为 $\log\log w+\log(\log(2X)/\log z)+O(1)=O_D(\log y)$，故每个固定整数 $j\ge1$ 有

$$
\sum_{t\le2X,\ t\in E}d_C(t)^j\ll XL^{-1}y^{O_{C,j,D}(1)}. \tag{5}
$$

### 5.1　全纯形式的正质量

先删掉 $g$，保留 $F(n)1_E(n+h)$ 和等差类。把 $n=rm$ 唯一分解为全部 $p\le z$ 的素幂部分 $r$ 与 $z$-粗数 $m$。这里 $r$ 是整数，不再是标记个数。约定 $P^+(1)=1,P^-(1)=\infty$。

若 $r>X^{1/10}$，记 $\alpha=1/\log z$，插入 $(r/X^{1/10})^\alpha$。先求 $m$ 的 $d_2$ 和，上界为 $(X/r)O(L)$。再求 $r$，得

$$
\ll XL e^{-y^2/10}\prod_{p\le z}(1-p^{-1+\alpha})^{-2}
\ll XL^{O(1)}e^{-y^2/10}.
$$

确实 $p^\alpha-1\ll\alpha\log p$，故一阶增量之和 $O(1)$，高阶绝对收敛。

余下 $F(n)=F(r)F(m)\le F(r)d_2(m)$。写 $m=uv$，付因子二可限 $u\le\sqrt{X/r}$，且 $u,v$ 都 $z$-粗。固定 $r,u$，记 $d=(r,\ell)$。因为 $(u,\ell)=1$，$ruv\equiv b\bmod\ell$ 当且仅当 $d\mid b$ 才可解；此时约去 $d$，$v$ 占模 $\ell/d$ 的一类。把 $v$ 放宽到 $[1,X/(ru)]$，类参数长度

$$
T=Xd/(ru\ell)\ge X^{9/20}/L^B\ge X^{0.44}.
$$

对 $w<p\le z,\ p\nmid rh$，自动 $p\nmid u\ell$，类参数到 $v\bmod p$ 是双射。$v$ 要粗、$ruv+h$ 要无标记，故须避开 $0,-h(ru)^{-1}$ 两个不同的类。$p\mid r$ 时逆元未必有，$p\mid h$ 时两根重合，所以这些素数一律不筛。对于平方自由积 $k$，交集计数为 $2^{\omega(k)}(T/k+O(1))$。取水平 $T^{1/3}$，与 $\log z$ 的对数比趋无穷。余项总和 $\ll T^{1/3}\log(2T)$。由 $1-2/p=(1-1/p)^2(1+O(p^{-2}))$ 得二维上筛

$$
\ll T\left(\frac{\log w}{\log z}\right)^2
\prod_{p\mid rh,\ p>w}(1-2/p)^{-1}
\ll T L^{-2}y^{O(1)} .
$$

末积的对数 $\ll L/(w\log w)$，用到了 $1\le r|h|\le X^2$。粗数 $u$ 的倒数和 $\le\prod_{z<p\le X}(1-1/p)^{-1}\ll y^2$。最后保留 $T$ 中的 $d$，

$$
\sum_{P^+(r)\le z}\frac{F(r)(r,\ell)}r
\ll(\log z)^a \prod_{p^e\parallel\ell}O((e+1)^2)\ll L^{a+o(1)}.
$$

对 $p\nmid\ell$ 用 (1) 和高幂尾。对 $p^e\parallel\ell$，局部因子至多 $\sum_{j\le e}(j+1)+\sum_{j>e}(j+1)p^{e-j}\ll(e+1)^2$。整个附加积至多 $d_2(\ell)^{O(1)}\ll_\epsilon\ell^\epsilon$。这就证明正质量 $\nu(n)=F(n)1_E(n+h)$ 连同 A 的全部限制满足 $\sum\nu\ll(X/\ell)L^{a-2+o(1)}$。

取固定大整数 $K$。由 (4)、(5) 的 $2K$ 次矩和 Cauchy，

$$
\sum\nu(n)d_C(n+h)^K\ll X^{1/2}(XL^{-1}y^{O_K(1)})^{1/2}.
$$

相对测度 $\nu$ 做 Hölder，零矩取 $1-1/K$ 次方，高矩取 $1/K$ 次方。与目标相比额外损失为 $\ell^{1/K}L^{(3/2-a)/K+o(1)}$。取 $(B+3/2-a)/K<\eta/2$，再吸收固定的 $y$ 幂。加第 4 节即 A。

### 5.2　Maass 改用一维筛

直接放掉等差类。以固定非负 $\Phi$ 盖住 $[0,1]$，筛 $|\lambda(n)|^2\Phi(n/X)$，只取 $p\in\mathcal Q,\ p\nmid hN$。于是每个平方自由积 $d$ 都能在 (4) 中取单位类 $-h$。局部密度

$$
D_p(1)^{-1}/(p-1)=1/p+O(p^{-2+2\vartheta}),
$$

因为 $D_p(1)=1+O(p^{-1+2\vartheta})$。这是维数一。删去 $hN$ 的大素因子只花有界因子。取水平 $X^\xi$，$0<\xi<1/(8(A_\pi+1))$，余项 $\ll X^{3/4+\xi(A_\pi+1)}$，而 $\xi L/\log z\to\infty$。筛后质量 $\ll X\log w/\log z\ll XL^{-1}y^3$。与 (5) 的 $j=2$ 配 Cauchy，得 $XL^{-1}y^{O(1)}$。全程没有假设 Maass 的 Ramanujan 界或 Sato–Tate 分布。

## 6　素数比较、下界和最优性

### 6.1　试错记录与 B 的确切输入

写 $V(W)=\prod_{p\le W}(1-1/p)$，$\Lambda_W(n)=V(W)^{-1}1_{(n,\prod_{p\le W}p)=1}$。Hughes 定理 5 的指数是 $C(1/2+\eta)-1$。令 $C=2$，即使重命名 $\eta$ 也只有 $XL^\eta$。另一条误路是拿二矩比硬减指数。$\sum d_2(n)^2\sim XL^3/\pi^2$ 来自 $\zeta(s)^4/\zeta(2s)$ 的首项，Hecke 二矩为 $O(X)$。范数比的 $L^{-3/2}$ 只在实际用这个范数的行有效。

定理 7 对 $F\le d_2$ 要求任意 $2\le s<t\le X$ 上 $\sum_{s<p\le t}F(p)/p\ge\delta\log(\log t/\log s)-E_0$。用 (1) 两端相减取 $\delta=a,E_0=O_\phi(1)$。该定理的误差为 $XL^{-1-\delta/2+\eta}\exp(\sum_{p\le X}F(p)/p)$，再用 (1) 得固定 $h\ne0$、乘法 $|f|\le F$ 时

$$
\sum_{p\le X}(\log p)f(p+h)
=\sum_{n\le X}\Lambda_W(n)f(n+h)+O_{\phi,h,\eta}(XL^{a/2-1+\eta}). \tag{6}
$$

这里 $L^{B_0(2)}\le W\le\exp(\sqrt L)$。以下固定 $W=L^{B_0}$，$B_0$ 足够大。

当 $f=\lambda$，先证任意频率的 $\sum_{j\le T}\lambda(j)e(\alpha j)\ll_\phi\sqrt T\log(2T)$。尖形式在各尖点衰减，故 $v^{\kappa/2}|\phi(u+iv)|$ 有界。在高度 $1/M$ 把 $\phi(u+\alpha+i/M)$ 与 $\sum_{M<j\le t}e(-ju)$ 积分，$M<t\le2M$。几何和上界 $\min(2M,1/\|u\|)$ 的积分是 $O(\log(2M))$。提取的系数带 $j^{(\kappa-1)/2}e^{-2\pi j/M}$，其倒数的上确界和总变差都是 $O_\kappa(M^{-(\kappa-1)/2})$。分部给每段 $O_\phi(\sqrt M\log(2M))$，二分相加。

把模型容斥截到 $J-1$ 个素数，$J=\lceil y^2\rceil$。若 $t(n)$ 为 $n$ 的不同 $\le W$ 素因子数，交错二项式余项 $\le\binom{t(n)}J\le d_2(n)$，支撑大小 $\le X(\sum_{p\le W}1/p)^J/J!\ll_A XL^{-A}$ 对每个 $A$ 成立。用四矩与 Hölder 吸收两个除数权和 $V(W)^{-1}$。每个保留模数 $d\le W^J=X^{o(1)}$，平移 $j=n+h>0$ 后用 $d^{-1}\sum_{a\bmod d}e(a(j-h)/d)$，上述全频界给每模 $O_\phi(\sqrt X L)$。故模型可任意省对数。

平凡特征的强结论来自 Assing–Blomer–Li 定理 1.3。原范围为 $\sigma=\pm1,\ f\ne0,\ \max(-f,0)\le Y<T,\ T+f\asymp T$，负号还需 $f>T$，有 $\sum_{Y<n\le T}\Lambda(n)\lambda(\sigma n+f)\ll_\phi T^{1-\delta}$。取正号 $f=h$，上端同取 $2X$，下端依次取 $\max(0,-h)$ 和 $X$ 再相减，覆盖 $0<|h|\le X$。高素幂成本 $X^{1/2+\vartheta+o(1)}$。这条幂次节约也适用于该文的 Maass 形式。


### 6.2　固定 h 的匹配下界

在 (6) 取 $f=F,h=2$，分别用上端 $X$ 和 $X/2$。同一个 $W=L^{B_0}$ 对两端都合法，因为 $W\le\exp(\sqrt{\log(X/2)})$ 最终成立。无需更换筛界。欲证

$$
\sum_{X/2<p\le X}(\log p)F(p+2)\gg_\phi XL^{a-1}/y^2, \tag{7}
$$

只须证同一模型的上半区下界，因 $\eta<a/2$ 时误差比目标小。

1. 非 CM 取 $M=1$，CM 取 $M=|\Delta_K|$。令 $r\le X^{1/4}$ 奇、平方自由、与 $NM$ 互素，CM 只取分裂因子。允许素数仍满足 (1)。将 $\prod_{q\le X^{1/32},\,q\text{允许}}(1+F(q)/q)\asymp L^a$ 展开并按权归一。$\log r$ 的期望 $\sum F(q)\log q/(q+F(q))\le L/16+O(1)$，故截掉 $r>X^{1/4}$ 至多丢 $1/4+o(1)$。于是 $\sum_r F(r)/r\gg L^a$。
2. 固定 $r$，取 $T=X/r,\ 0.6T<P<0.9T$ 的素数，规定 $P\equiv r^{-1}\bmod M$，置 $n=rP-2$。则 $X/2<n\le X$，$P>\sqrt{X+2}$，所以分解唯一。CM 时 $\chi_K(r)=1$ 保证 $P$ 分裂，且 $rP-2\equiv-1\bmod M$ 同时避开所有分歧素数。特别 $\Delta_K=-3$ 时若任取 $r\equiv2\bmod3$，分裂 $P\equiv1\bmod3$ 会使 $3\mid n$，现有限制强制 $r\equiv P\equiv1\bmod3$。
3. $n$ 为奇数，奇 $q\mid r$ 也不整除 $n$。对于 $2<q\le W,\ q\nmid rM$ 排除 $P\equiv2r^{-1}\bmod q$。对平方自由积 $d\le W^s$，交集质量由 Siegel–Walfisz 给出，为
   $$(\operatorname{Li}(0.9T)-\operatorname{Li}(0.6T))/(\varphi(M)\varphi(d))+O_A(TL^{-A}).$$
   因 $\log T\asymp L$ 且 $s$ 固定，适用范围足够。密度 $1/(q-1)$，维数一，筛积 $\gg1/\log W$。先取充分大的 $s$ 再取 $A>B_0s+4$，下筛得 $\gg_\phi T/(L\log W)$ 个候选。
4. 用第 2 节的区间误差，删 $F(P)<y^{-2}$ 至多损失 $O_\phi((T/L)(y^{-2}+y^{1/2}L^{-1/4}))=o(T/(L\log W))$。这里对所有分裂素数先作绝对上界，无需在大模数上证明分布。剩下每个 $F(rP)\ge F(r)y^{-2}$。乘 $V(W)^{-1}\asymp\log W$，再求 $r$ 得 $(X/L)y^{-2}\sum F(r)/r\gg XL^{a-1}/y^2$。由 (6) 得 (7)。

令 $s(j)=\overline{\lambda(j)}/F(j)$，零处为零。在 (7) 用 $X-2$ 代 $X$。令 $g_X(1)=1$，只在 $p\in((X-2)/2,X-2]$ 上赋 $s(p+2)$，其余素数和所有高素幂赋零，再互素乘法延拓。范围内两个被选素数之积超过上限。于是 A 在 $h=-2,\ell=1,I=[1,X]$ 的和恰为 $\lambda(3)+\sum F(p+2)$，移去对数最多花 $L$。这就给 1 有界权上确界 $\gg_\phi XL^{a-2}/y^2$。

另验一次对数指数。允许位移变动时，不用 Hughes 也可把 $X/2<p\le3X/4$ 和 $1\le u\le X/4$ 交换求和。由 Wirsing 渐近在两个可比端点相减，每个 $p$ 有 $\sum_u F(p+u)\gg XL^{a-1}$。对 $u$ 平均找到某个 $u$ 使 $\sum_p F(p+u)\gg XL^{a-2}$。取 $h=-u$、区间 $(X/2+u,3X/4+u]$，同样设相位。这不能指定 $u=2$。

### 6.3　Type A 反例逐项验算

- **任意模数。** 整数 $X=\ell$，$b=1,h=1,g=1$，全区间只剩 $n=1$，归一化 $(\ell/X)S=1$。
- **同点权。** 上面的 $s(j)$ 包括零点也满足乘法性。$\lambda(j)s(j)=F(j)$，所以在移位素数端同点再乘任意权不可能一致省半次对数，因 (7) 且 $a>1/2$。上界 $XL^{a-1+o(1)}$ 可用第 5 节正质量在 $j-2$ 上筛，再乘 $L$，小于筛界的素数只花 $X^{o(1)}$。
- **任意大正位移和可选相位。** 每个 $1\le j\le X$ 选互异素数 $q_j>X$，用 CRT 指定 $h+j\equiv q_j\bmod q_j^2$。每个标签只出现于本项且恰一次。其余素数值取 1，标签取单位相位，完全乘法延拓。A 可取得 $\sum F(n)\asymp XL^{a-1}$。非 CM 固定 $m$ 的角度和也可对齐至 $\sum^*(\log p)|U_m|\asymp_m X$。若改令每个 $p+h$ 被独有的 $q_p^{\lceil3y\rceil}$ 整除，中央层为空，破坏完整局部律。
- **无同点权的 B 也需控制位移。** 固定 $X\ge2$，取满级 $\Delta$。由 ST 可选平方自由 $D$ 有任意多个 $q>X,\ F(q)>3/2$ 的因子且 $\sum_{q\mid D}1/q<1/10$。取 $h=Dk-2$，在 $k\le T$ 用均方根范数，先固定 $D$ 让 $T\to\infty$。$p=2$ 项限 $(k,D)=1$，由乘法性和 (4) 的内支撑正下盖对单位类求和，平方范数下极限 $\gg F(D)^2\prod_{q\mid D}D_q(1)^{-1}\gg F(D)^2$。这里全纯 $D_q(1)=1+O(1/q)$。其余 $p-2$ 为模 $D$ 单位，用尺度 $DT$ 的 $[0,2]$ 光滑上盖，(4) 除 $T$ 后平方范数上极限 $O(D/\varphi(D))=O(1)$。逆三角不等式加上对数权后为 $\gg F(D)-O_\phi(X)$ 的下界。最后令 $\omega(D)$ 增大，$F(D)>(3/2)^{\omega(D)}$。故固定 $X$ 的上确界已经无界。
- **CM 的角度相关。** 平凡特征、$m=2$、$h$ 为 $|\Delta_K|$ 非零倍数、$g=\chi_K$。惰性处 $U_2=-1,\chi_K(p+h)=-1$，分裂处 $U_2=F(p)^2-1=1+2\Re\xi(\mathfrak p)$ 平均为 1。故带 $\log p$ 的和 $\sim X$。

## 7　两条局部律共用的纸笔工具

以下只取非 CM。定义 $\Omega(n)=\sum_q v_q(n)$（计重数），

$$
D_v(k)=\frac{e^{-(k-v)^2/(2v)}}{\sqrt{2\pi v}},\qquad
\mathcal P_h(J,k;u)=\frac1X\sum_{\substack{p\le X,\ p+h>0\\\theta_p\in J,\ u(p+h)=k}}^*\log p.
$$

对 $t\in[-1/2,1/2]$ 写 $z=e(t),E_v(t)=\exp(v(z-1))$。乘 $e(-kt)$ 积分就是取第 $k$ 个系数，$E_v$ 给 Poisson 质量，负 $k$ 为零。其与 $D_v(k)$ 一致相差 $O(1/v)$。理由是 $|E_v|\le e^{-cvt^2}$，$|t|\le1/10$ 内指数与 $2\pi ivt-2\pi^2vt^2$ 相差 $O(v|t|^3)$，沿两指数连线积分，函数差的积分 $\ll\int_\mathbb R v|t|^3e^{-cvt^2}dt\ll1/v$。两尾指数小，整线高斯 Fourier 变换恰为 $D_v(k)$。

对角度区间 $J$ 作偶延拓，把圆上相接弧合并。上界外扩 $1/M$、下界内缩 $1/M$，空集用零，整圆用一，故端点和单点也处理到了。每段弧用 Selberg 次数 $M$ 的三角多项式夹逼，积分误差 $O(1/M)$，至多两段，叠加并偶化。单侧夹逼保证 $L^1$ 范数有界，故 Fourier 系数 $O(1)$。由 $2\cos jt=U_j-U_{j-2}$，$U_{-1}=0$，换基每项至多合两项。零系数由正交性等于对 $\mu$ 的积分，即 $\mu(J)+O(1/M)$。所以若某层的正测度总质量为 $D_v(k)+O(\epsilon_0)$，其余矩至多 $\epsilon_m$，则区间误差为

$$
O(\epsilon_0+M^{-1}+\sum_{m=1}^M\epsilon_m). \tag{8}
$$

这免去对不可数个区间取并。任意素数子集上换成普通计数除 $\pi(X)$ 的差至多 $X^{-1}\sum_{p\le X}\log(X/p)+|L\pi(X)/X-1|\ll1/L$，第一和即 $\int_2^X\pi(u)du/u$。


## 8　C1 的完整变量与例外集

**结论。** 在整数 $1\le h\le X$ 中，除去 $O_\phi(Xy^{-1/3})$ 个后，同时对所有区间 $J\subset[0,\pi]$ 和 $k\in\mathbb Z$ 有

$$
\mathcal P_h(J,k;\Omega)=\mu(J)D_y(k)+O_\phi(y^{-3/4}).
$$

### 8.1　正次数的均方

令 $P_m(\alpha)=\sum_{p\le X}^*(\log p)U_m(\cos\theta_p)e(p\alpha)$，$G(\alpha)=\sum_{n\le2X}g(n)e(n\alpha)$。取一个固定于所有 $h$ 的 1 有界乘法 $g$。$G\overline{P_m}$ 第 $h$ 个系数对应 $n-p=h$，故 Parseval 给

$$
\sum_{h\le X,\ h\ge1}\left|\sum_{p\le X}^*(\log p)U_m(\cos\theta_p)g(p+h)\right|^2
\le\int_0^1 |P_mG|^2d\alpha. \tag{9}
$$

又 $\int|P_m|^2\ll(m+1)^2XL,\ \int|G|^2\le2X$。取主弧 $(a',q)=1,\ q\le L^4,\ |\beta|=|\alpha-a'/q|\le2L^4/X$。不同既约分数间距至少 $L^{-8}$，故最终不交。弧外用 Dirichlet 分母上限 $\lfloor X/L^4\rfloor$，若所得 $q\le L^4$ 就已落入弧内，所以 $L^4<q\le X/L^4$，逼近误差 $\le1/q^2$。Montgomery–Vaughan 推论 1 给长度 $T=2X$、$R_0=L^4/2\le q\le T/R_0$ 时

$$
|G|\ll T/\log T+T(\log R_0)^{3/2}/\sqrt{R_0}\ll X/L.
$$

主弧对 $1\le m\le y^2$ 将 (2) 按单位类相加，分部加 $e(p\beta)$ 付 $O(1+X|\beta|)$。初段和 $p\mid q$ 只花 $O((m+1)(\sqrt X L+\log(2q)))$ 再乘该损失。故 $P_m\ll_{\phi,A} XL^{-A}$ 对任意 $A$ 成立。次弧用 $G$ 上确界和 $P_m$ 二矩，主弧反过来，(9) 最多 $\ll_\phi(m+1)^2X^3/L$。

令 $B_m(h,k)$ 是固定 $\Omega(p+h)=k$ 层的 $U_m$ 矩，带 $\log p/X$。取 $g(n)=z^{\Omega(n)}$，先积分绝对值再取 $k$ 上确界。用 $\|b\|_2^2=X^{-1}\sum_{1\le h\le X}|b(h)|^2$，由 Minkowski 得

$$
\|\sup_k|B_m(h,k)|\|_2\ll_\phi (m+1)/\sqrt L. \tag{10}
$$

### 8.2　零次数需要单独中心化

写 $G_t^0(\alpha)=\sum_{n\le2X}(z^{\Omega(n)}-E_y(t))e(n\alpha)$。要证

$$
\int_{-1/2}^{1/2}\left(X^{-3}\int_0^1|P_0G_t^0|^2d\alpha\right)^{1/2}dt
\ll_\phi y^{-1}(\log(2y))^{O(1)} . \tag{11}
$$

次弧分别对 $g$ 和常数 1 用前面的界，贡献 $O(L^{-1/2})$。主弧由 Siegel–Walfisz、单位类指数和 $c_q(a')=\mu(q)$ 与分部得

$$
P_0=\frac{\mu(q)}{\varphi(q)}\int_0^X e(u\beta)du+O_{\phi,A}(XL^{-A}).
$$

与上段一样，$\sqrt X$ 以前平凡处理，任意省对数可吸收类数和弧宽。主项绝对值 $\ll X/(\varphi(q)(1+X|\beta|))$。若 $q>y^6$ 或 $X|\beta|>y^6$，用 $\varphi(q)\gg\sqrt q$ 得 $P_0\ll Xy^{-3}$，配 $\int|G_t^0|^2\le8X$ 即够。余下小弧记 $\mathfrak S$，有

$$
\int_{\mathfrak S}|P_0|^2\ll X\sum_{q\le y^6}1/\varphi(q)\ll X\log(2y).
$$

每个 $q$ 有 $\varphi(q)$ 段，积分 $(1+X|\beta|)^{-2}$ 给 $O(1/X)$，总弧长 $O(y^{18}/X)$ 足以控制余项。末步展开 $q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)$，用 $\sum1/(d\varphi(d))<\infty$。

**小弧上算前缀。** 先去掉 $\beta$，取 $X/y^{30}\le s\le2X$。按 $d=(n,q)$ 写 $n=dj,Q=q/d$，则 $(j,Q)=1$。在单位群上展开 $e(a'j/Q)$，系数模不超过 1。完全乘法给 $z^{\Omega(dj)}=z^{\Omega(d)}z^{\Omega(j)}$。

非主角色 $\chi\bmod Q$ 的和 $\sum_{j\le s/d}\chi(j)z^{\Omega(j)}$ 可任意省对数。取 $Z=\exp(L/y^2)$。最大素因子不超过 $Z$ 的数至多

$$
(2X)^{1-1/\log Z}\prod_{p\le Z}(1-p^{-1+1/\log Z})^{-1}\ll XL^{O(1)}e^{-y^2}.
$$

有大于 $Z$ 的素因子重复者至多 $O(X/Z)$。余下唯一写 $j=rP$，$\max(Z,P^+(r))<P\le s/(dr)$。固定 $r$，权为常数 $\chi(r)z^{\Omega(r)+1}$ 乘 $\chi(P)$。非空区间两端对数都至少 $L/y^2$，$Q\le y^6$，故 Siegel–Walfisz 给 $O_A((s/(dr))L^{-A-2})$，求 $1/r$ 即可。对常数项令 $z=1$ 同理。

主角色系数为 $c_Q(a')/\varphi(Q)$。将 $(j,Q)=1$ 展成 $\sum_{e'\mid(j,Q)}\mu(e')$。对 $u=s/(de')$，Selberg–Delange 一致给

$$
\sum_{j\le u}z^{\Omega(j)}=u(\log u)^{z-1}H(z)+O(u(\log u)^{\Re z-2}),\qquad
H(z)=\frac1{\Gamma(z)}\prod_p\frac{(1-1/p)^z}{1-z/p}.
$$

确实 Dirichlet 级数除去 $\zeta(s')^z$ 后，在 $\Re s'\ge3/4$、$|z|\le1+\epsilon<2^{3/4}$ 上局部因子 $1+O(p^{-2\Re s'})$。故解析因子满足定理条件，$H(1)=1$，函数和导数一致有界。由于 $de'\le q\le y^6$，$\log u=L+O(\log(2y))$，替换主幂为 $E_y(t)$ 的代价为 $O(\log(2y)/L)$。扣去常数序列的贡献后，这个前缀恰为

$$
sE_y(t)C_q(z)+O(Xy^{-29}),\qquad
C_q(z)=\sum_{d\mid q}\frac{c_Q(a')}{d\varphi(Q)}
\sum_{e'\mid Q}\frac{\mu(e')}{e'}[z^{\Omega(de')}H(z)-1].
$$

$Q=q/d$ 随 $d$ 变。中括号 $\ll |t|(1+\Omega(de'))$，$\Omega(de')\le\log q/\log2$，再用两个调和和及 $|c_Q(a')|\le\varphi(Q)$，得 $C_q(z)\ll |t|(\log(2y))^{O(1)}$。误差中固定的 $y$ 幂都被 $1/L$ 吸收。若 $s<X/y^{30}$，原前缀及主项都包含在 $O(Xy^{-29})$。

现在加回 $e(n\beta)$。线性主项变成 $E_y(t)C_q(z)\int_0^{2X}e(u\beta)du$，只有误差要乘 $O(1+X|\beta|)=O(y^6)$。故

$$
|G_t^0|\ll X(|t|e^{-cyt^2}(\log(2y))^{O(1)}+y^{-10}).
$$

结合小弧二矩和 $\int |t|e^{-cyt^2}dt\ll1/y$ 即 (11)。

### 8.3　一次性选出好位移

把 (9) 应用于中心化序列，再用 Minkowski。常数序列给各层 Poisson 质量乘 $X^{-1}\sum^*\log p=1+O_{\phi,A}(L^{-A})$。由 (11) 与第 7 节得 $\|\sup_k|B_0(h,k)-D_y(k)|\|_2\ll_\phi y^{-1}(\log(2y))^{O(1)}$。阈值 $y^{-3/4}$ 的 Chebyshev 代价为 $O_\phi(Xy^{-1/2}(\log(2y))^{O(1)})$。正次数 $1\le m\le M=\lfloor y^2\rfloor$ 阈值取 $y^{-5}$，由 (10) 并集代价

$$
\ll X y^{10}L^{-1}\sum_{m\le M}(m+1)^2\ll Xy^{16}/L .
$$

合计 $\ll_\phi X y^{-1/3}$。好位移由 (8) 得误差 $\ll y^{-3/4}+y^{-2}+y^{-3}$。角度与层号不改变例外集。


## 9　C2 固定位移与截断

固定非零整数 $h$。取 $Z_0=\exp(L^{1/4})$，$D_0=\exp(L^{1/3})$，$u_0(n)=\sum_{q\le Z_0}v_q(n)$，$v=\log\log Z_0=y/4$。要对所有 $J,k$ 证

$$
\mathcal P_h(J,k;u_0)=\mu(J)D_v(k)+O_{\phi,h}(1/y).
$$

仍令 $z=e(t)$。以 Dirichlet 卷积写 $z^{u_0}=1*b_z$，其中 $b_z(1)=1$，$q\le Z_0$ 时 $b_z(q^j)=(z-1)z^{j-1}$，其余素幂为零。逐素数把差分相加即得恒等式。$|b_z|\le d_2$。

1. 在带 $\log p/X$ 的第 $m$ 次矩展开，$0\le m\le y^2$。$p+h$ 是 $[1,2X]$ 中不同整数，$d$ 的倍数至多 $2X/d$。令 $\alpha=1/\log Z_0$，插入 $(d/D_0)^\alpha$，得
   $$
   (m+1)L\sum_{d>D_0}\frac{|b_z(d)|}d
   \le(m+1)L e^{-L^{1/12}}\prod_{q\le Z_0}\left(1+\frac2{q^{1-\alpha}-1}\right)
   \ll(m+1)L^{O(1)}e^{-L^{1/12}}.
   $$
   把分母换成 $\varphi(d)$，局部非平凡项仅多 $(1-1/q)^{-1}$，同界。
2. 若 $(d,h)>1$，同余 $p\equiv-h\bmod d$ 迫使 $p\mid h$。合法的 $p+h$ 处除数权和至多 $d_3(p+h)$，总成本只依赖 $h$ 再乘 $(m+1)/X$。对剩余模数调用素数进程估计时，删去有限坏素数和 $p+h\le0$ 的素数，即使 $p+h=0$ 也可逐模扣除，代价 $\ll_{\phi,h}(m+1)D_0\log(2D_0)/X$。
3. 正次数把 (2) 乘 $|b_z(d)|$ 求和，得 $\ll D_0\log(2D_0)\exp(-c_\phi\sqrt L/y^2)$，由于 $L^{1/3}=o(\sqrt L/y^2)$ 仍任意省对数。
4. 零次数必须用 Bombieri–Vinogradov。令 $E(d)$ 是单位类中 $\sum\log p$ 与 $X/\varphi(d)$ 差的最大绝对值。$D_0\le X^{1/2}L^{-B(A)}$ 最终成立，故 $\sum_{d\le D_0}E(d)\ll_A XL^{-A}$，去高素幂总成本 $O(D_0\sqrt X L^2)$。由平凡类计数有 $E(d)\ll XL/\varphi(d)$。故
   $$
   \sum_{d\le D_0}|b_z(d)|E(d)
   \le\left(\sum E(d)\right)^{1/2}
      \left(XL\sum_{d\le D_0}O(d_4(d)/\varphi(d))\right)^{1/2}.
   $$
   末和由 $\prod_{q\le D_0}(1+4/q+O(q^{-2}))$ 控制，增大 $A$ 即可。逐模 Siegel–Walfisz 到 $D_0$ 会越界。
5. 用第一步延长主项。每个局部因子用 $\varphi(q^j)=(q-1)q^{j-1}$ 求几何和，得到
   $$
   \sum_{(d,h)=1}\frac{b_z(d)}{\varphi(d)}
   =\prod_{\substack{q\le Z_0\\q\nmid h}}\left(1+\frac{z-1}{(q-1)(1-z/q)}\right)
   =e^{v(z-1)}H_{h,Z_0}(z).
   $$
   逐项提出 $\exp((z-1)/q)$，余因子为 $1+O(q^{-2})$、导数 $O(q^{-2})$，对 $|z|\le1$ 一致。直接求积的导数，避免小因子为零时取对数。由 Mertens，$\sum_{q\le Z_0,q\nmid h}1/q-v=O_h(1)$，故 $H(1)=1$ 且 $|H(z)-1|\ll_h|z-1|$。积分差 $\ll_h\int |t|e^{-cvt^2}dt\ll_h1/v$。取系数、换高斯、再按 (8) 取 $M=\lfloor y^2\rfloor$，结论成立。

## 10　Type B 缺口与后续攻关

这里区分已被反例否定的 Type A 与尚缺证明的 Type B。C1 的例外集容得下任何指定位移。C2 漏掉的素数倒数和为 $3y/4+O(1)$。这两个事实都不否定逐位移的完整联合局部律。

有了零次数完整局部公式后，一个足够的正次数输入是对 $1\le m\le y^2$ 一致有

$$
\sup_{|z|=1}\left|\sum_{p\le X}^*(\log p)U_m(\cos\theta_p)z^{\Omega(p+h)}\right|
\ll_{\phi,h} X y^{-3}.
$$

因为 (8) 累加只花 $y^2$。若只求定性 $o(1/\sqrt y)$，先固定 $M$，各次数做到 $o_m(X/\sqrt y)$，再令 $M\to\infty$，保留零系数误差 $O(D_y(k)/M)$ 即可。单独 $o_m(X)$ 不够。

**Vaughan Type I 失去自由变量的那一行。** 取对称幂及有限角色扭的系数 $A$，令 $M=A^{*-1}$，$B(n)=A(n)\log n$，$\Lambda_\pi=M*B$。这段 $M$ 指卷积逆。用 $M*A=1_{\{1\}}$，先把 $M$ 分成 $\le U$ 和 $>U$，长项用 $B=A*\Lambda_\pi$ 再按 $V$ 分，得

$$
\Lambda_\pi=M_{\le U}*B-M_{\le U}*A*(\Lambda_\pi)_{\le V}
+(\Lambda_\pi)_{\le V}+M_{>U}*A*(\Lambda_\pi)_{>V}.
$$

用 Hughes 第 2 节引理 14 在 $N'=n+h$ 上标因子，记相应权为 $a(N')$。第一项恰含

$$
\sum_{d\le U}M(d)
\sum_{\substack{N'\equiv h\bmod d\\1\le N'-h\le X,\ N'>0}}
a(N')A((N'-h)/d)\log((N'-h)/d).
$$

第二项也含同一长变量系数，只少了对数。Hughes 第 3 节引理 22 处理的是经典 $A=1$ 的进程和。若 $N'=pr$，现在多出的 $A((pr-h)/d)$ 同时依赖 $p,r$，即便 $d=1$ 也无法写成只依赖余因子的权。(2) 只控制素数进程。第 4 节的移位卷积也没有给所有对称幂次数的同秩版本。

另一处是在 Hughes 第 8 节式 (8.15) 一类双线性估计中，任意乘法函数可携带 $n^{i\tau}$，$\tau$ 大至 $X^2$。固定 $m$ 时这里的无零区只保证可移 $c'/L$，对长度 $X^c$ 只省 $e^{-cc'}$。二矩也排除不了孤立大值。就算专门利用 $z^\Omega$ 的相位处理高频，仍须补上前面那行 Type I。后续应先证明这一带系数的放大器进程估计，再追踪次数增长，不能只增加标记带。

## 11　八条推论的手算核对

前六项保留 A 的区间、同余和正自变量约定。

1. $\mu$、Liouville 函数 $(-1)^\Omega$ 都是 1 有界乘法函数，各给 $O(R)$。
2. 任意导子的 Dirichlet 角色在非单位上补零，仍有乘法性与单位界，故一致 $O(R)$。
3. $u$ 为任意有限维整格值加性统计，互素时相加。把 $1_{u(n+h)=j}$ 写成 $\int e(t\cdot(u(n+h)-j))dt$，对单位环面概率测度积分。每个频率的权乘法且模为 1，故 $O(R)$，常数不随维数变。
4. 上一项再乘 $d_C(n+h)$，每个频率照样满足 A。取零统计得纯除数权。
5. $P^+\le Y$ 与 $P^->Y$ 的指示函数对 $Y\ge1$ 均乘法且在 1 处为 1，故一致 $O(R)$。
6. 第二个全纯新形式 $\psi$ 权至少为 2 时，$\lambda_\psi$ 与 $|\lambda_\psi|^2$ 分别由 $d_2$ 与 $d_2^2\le d_4$ 控制，常数不依赖 $\psi$。第一因子仍是 $\lambda_\phi$。
7. 在 (6) 取 $h=2,\ f=\lambda g$，$g$ 为任意 1 有界乘法权，模型比较成立。平凡特征时正负两部分对数加权绝对质量之和由 (7) 控制，差由 ABL 在两端相减为 $O_\phi(X^{1-\delta})$，故各 $\gg_\phi XL^{a-1}/y^2$。
8. C1 好位移且 $|k-y|\le M_0\sqrt y$ 时，全区间质量 $\gg_{M_0}1/\sqrt y$。将区间质量减去全质量乘 $\mu(J)$，再除全质量，条件角度误差为 $O_{\phi,M_0}(y^{-1/4})$。两种归一化都成立。


## 12　外部输入账本与证据边界

下表所列是直接引用的外部结果。本文承担从这些结果到上述估计的推导。文献核对以 2026-12-13 可见的 arXiv 版本、作者勘误和期刊记录为界，不从检索未命中推断优先权。

| 用途 | 原始入口与使用范围 |
| --- | --- |
| 局部界 | [Deligne](https://doi.org/10.1007/BF02684373)、[Miyake](https://doi.org/10.1007/3-540-29593-3) 给全纯好坏因子。Maass 用 [Blomer–Brumley 定理 1](https://arxiv.org/abs/1003.0559) 的全处界。 |
| 解析矩 | [Gelbart–Jacquet](https://doi.org/10.24033/asens.1355) 伴随提升，[Harcos–Thorner 第 2 节](https://arxiv.org/abs/2508.10844) 的 Rankin–Selberg 极点、导子、凸性。取绝对平方后使用对偶表示。 |
| 素数均值和扭 | [Newton–Thorne II 定理 A](https://arxiv.org/abs/2009.07180)、[Thorner 定理 1.1、2.1(1)、命题 6.2](https://arxiv.org/abs/2404.06482v2)、[Hoffstein–Ramakrishnan 定理 C(3)](https://doi.org/10.1155/S1073792895000225)、[CM 定理 3.2.3(a)、3.2.5 及 (3.10) 后的逆向说明](https://arxiv.org/abs/1305.5443)。 |
| 平均、筛、进程 | [Wirsing](https://doi.org/10.1007/BF01351892)、[Shiu](https://doi.org/10.1515/crll.1980.313.161)、[Opera de Cribro](https://doi.org/10.1090/coll/057) 的基本引理、[Iwaniec–Kowalski](https://doi.org/10.1090/coll/053) 与 [Montgomery–Vaughan 专著](https://doi.org/10.1017/CBO9780511618314) 的素数定理、Mertens、Siegel–Walfisz 和 BV。 |
| 非对角 | [Harcos 原定理 1](https://arxiv.org/abs/math/0101096) 配 [2023 勘误](https://www.renyi.hu/~gharcos/additive_erratum.pdf)，只用二元平滑卷积。 |
| 移位素数 | [ABL 定理 1.3](https://arxiv.org/abs/2005.13915) 用平凡特征范围。[Hughes v1 定理 3、5、7](https://arxiv.org/abs/2612.15815v1) 的定理 7 是固定移位锐度与 (6) 的预印本输入，推论 11 的显式层公式特取 $h=2$。 |
| 角度局部律 | [Montgomery–Vaughan 推论 1](https://doi.org/10.1007/BF01390204) 的次弧估计、[Tenenbaum II.5](https://doi.org/10.1090/gsm/163) 的 Selberg–Delange、[Vaaler](https://doi.org/10.1090/S0273-0979-1985-15349-2) 的 Selberg 多项式。 |

**相近结果的分界。** [Jiang–Lü 定理 1.1 与 2.1](https://arxiv.org/abs/2204.08215) 是满级比较，前者假设总二矩 $\ll XL^c$，避开 $[L^{16(c+2)},X^\delta]$ 素因子的二矩 $\ll Xy^\gamma/L$，$0<\delta<1/22$，给 $Xy^{(\gamma+1)/2}/L$。用 (3) 可取 $c=C^2-1,\gamma=C^2$。后者含固定尖系数及其乘 Möbius 的 $Xy/L$ 情形。[Walsh v2 定理 1.1](https://arxiv.org/abs/2610.40439v2) 处理移位除数乘积，第 1.2.4 节讨论平方 Hecke 系数的展望。复特征下平方和绝对平方必须区分。[Pitt](https://doi.org/10.1090/S0894-0347-2012-00750-4) 的满级 $p-1$ 结果早于 ABL。[Blomer 等定理 3.3](https://arxiv.org/abs/2111.01601) 有特殊特征与平滑条件，[Zhao 式 (1.1)](https://ems.press/content/serial-article-files/38157) 是同点 $\lambda(n)\Lambda(n)e(\alpha\sqrt n)$。[Elliott–Moreno–Shahidi](https://doi.org/10.1007/BF01458543) 是 Ramanujan 系数绝对值的历史背景。

另核对了[多项式自变量](https://arxiv.org/abs/2604.18923)、[族中典型和](https://arxiv.org/abs/2609.14915)、[族中角度中心极限](https://arxiv.org/abs/2611.16550)、[异秩卷积](https://arxiv.org/abs/2610.20182)、[GL(3) 位移平均](https://arxiv.org/abs/2510.15799)、[一般秩位移平均](https://arxiv.org/abs/2511.23096)、[范数型符号改变](https://arxiv.org/abs/2206.01947) 和[指数和有效化](https://arxiv.org/abs/2609.11070)的研究对象。它们均未用作本文证明的前提。

**复核顺序。** 先验 (1)、(2)、(4) 的解析输入，再验第 4 节双射和第 5 节两个类的区分，最后分别验 (6)、(11) 和 BV 加权。有限脚本以整数核验两种 $q$ 展开、Hecke 关系及若干组合恒等式，不能证明渐近式。可先形式化标记计数、CRT、双射、有限 Fourier 及指数算术，再把 Harcos、Rankin–Selberg、对称幂素数定理、Hughes、BV 与 Selberg–Delange 作为明确外部接口。当前是无条件纸面证明稿，未经同行评议，未编译 Lean，也没有公理审计记录。本文不推出任何指定哥德巴赫目标的表示数结论。

