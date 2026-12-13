# 数域双点分布与高斯短盒的纸笔推导

这里有两种不同的消去问题。给定 $z,z+1$ 的素因子个数，要限制某对整数值出现的频率，可以把大素因子留作有界个数的未知项。要判断两个计数的奇偶关系，一个未知项就能改变答案。先在一般数域分清这两种精度，再到高斯平面研究带相位的短和。

## 1　移动同余类上的双点耦合

固定数域 $K$，次数 $n$，复嵌入的共轭对数 $r_2$，判别式 $d_K$。令 $\ell=\log X,\ U=\log\ell,\ P=N\mathfrak p$，元素范数记作 $Nz=N((z))$。以下隐常数可依赖 $K$ 和固定的有界正体积 Lipschitz 域 $\mathcal B$。Minkowski 嵌入在每对复位取一个普通复坐标。均匀取

$$
z\in\mathcal O_K\cap X^{1/n}\mathcal B,\qquad
z\equiv\beta\pmod{\mathfrak a},\qquad z\ne0,-\eta .
$$

这里 $A=N\mathfrak a\le X^{1/4}$，$\beta,\eta\in\mathcal O_K$ 任意。用平衡域保留实际的平移方向。若单位群无限，单靠范数上界连单位都数不完。以下运算用理想分解，不要求主理想性。

### 1.1　格点误差从哪里来

令 $V=X\operatorname{vol}(\mathcal B)/(2^{-r_2}\sqrt{|d_K|})$。范数为 $D_0$ 的整理想对应的格行列式是 $D_0$ 倍的整数环行列式。格内非零元 $x$ 满足 $D_0\mid Nx$ 且 $Nx\ll_K\|x\|^n$，所以最短向量长度 $\gg_K D_0^{1/n}$。Minkowski 第二定理给逐次极小量之积 $\ll_K D_0$，故第 $n$ 个也 $\ll_K D_0^{1/n}$。取这 $n$ 个独立向量张成子格，基本平行体直径 $\ll_K D_0^{1/n}$，指数有界。逐陪集铺平行体，误差只在边界附近。将有限个 Lipschitz 参数片各边按 $D_0^{1/n}/X^{1/n}$ 细分，每小片只遇有界多个格胞。因此任一剩余类的点数为

$$
V/D_0+O\bigl(1+(X/D_0)^{1-1/n}\bigr).
$$

删两点仍成立。若 $\mathfrak a\mid\mathfrak d$、$D_0=N\mathfrak d$ 且 $A\le D_0\le X$，对原同余类内相容的细分类，除以实际样本数得 $A/D_0+O((A/X)^{1/n})$。这里也算进了分母的误差。

这个误差对剩余类代表没有依赖。若先要求 $z$ 在原类中，再要求某个素理想幂整除 $z+\eta$，即使 $\eta$ 远大于盒径，仍只是在原盒中数一个剩余类。到第 3 节改用整个 $(z+\eta)$ 的范数来限制大素因子时，这一优势便消失了。尤其不能把第 1 节的任意位移原封不动搬到完整差值估计，取 $\eta=0$、两端同一种计数，差值恒为零。

### 1.2　哪些数字还随机

取 $y=X^{1/(10^5nU)}$。每个 $P\le y$ 独立在完备化的 $\beta+\mathfrak a\widehat{\mathcal O}_{K,\mathfrak p}$ 上取加法 Haar 概率元 $Z_{\mathfrak p}$。同一处读一对赋值 $v_{\mathfrak p}(Z_{\mathfrak p}),v_{\mathfrak p}(Z_{\mathfrak p}+\eta)$，两端必须共用样本。例如 $\eta=0$ 时两数相同。

设 $b=v_{\mathfrak p}(\mathfrak a),\ e=\lfloor\log y/\log P\rfloor$。第 $i=0,1$ 端默认值是 $\min(b,v_{\mathfrak p}(\beta+i\eta))$，这里 $i$ 表示端点编号，$v(0)=+\infty$。低于 $b$ 则固定，达到 $b$ 才有随机尾。把赋值截至 $b+e$。局部偏离默认对的概率至多 $2/P$，**严格超过**截断高度的概率至多 $2/P^{e+1}$。对 $P\le\sqrt y$ 每项至多 $2/y$，其余至多 $2/P^2$。因每个有理素数上至多 $n$ 个素理想，合计 $O_K(y^{-1/2})$。实际分布每端超限只指定一个额外同余类，模数范数 $AP^{e+1}\le Ay^2$，合计另付 $O_K(y(A/X)^{1/n})$。直接把所有强制整除都记作随机出现，会破坏下面的阶乘矩估计。

举个有强制赋值的例子。在有理整数中取模 $8$ 的零类，位移为四。二进处令 $z=8u$，则 $v_2(z)=3+v_2(u)$，而 $v_2(z+4)=2$。若只记录到二次幂，会把每一对都记成 $(2,2)$。按上面的规则，默认对是 $(3,2)$，偏离概率恰为一半，记录到 $3+e$ 后遗漏概率恰为 $2^{-e-1}$。此处再把两端的单点规律独立相乘虽碰巧无碍，改成位移八就会出错，因为 $u,u+1$ 不可能同时为偶数。

### 1.3　有限差分控制全部事件

任取截断配置测试函数 $|F|\le1$，记 $x_T$ 为仅保留 $T$ 内坐标、其他恢复默认的配置。由二项式相消，

$$
F(x)=\sum_S\Delta_S F(x),\qquad
\Delta_S F=\sum_{T\subseteq S}(-1)^{|S|-|T|}F(x_T).
$$

只要 $S$ 中有一处默认，差分便为零。其余项绝对值至多 $2^{|S|}$。令 $m$ 为偏离数，$r=\lceil100U\rceil$。保留 $|S|<r$，若 $m<r$ 即得全式；否则用 $\binom mj\le\binom mr\binom rj$，余项至多 $2\cdot3^r\binom mr$。由[数域 Mertens 定理](https://arxiv.org/abs/2007.10313)及独立性，

$$
2\cdot3^r\mathbb E_{\rm loc}\binom mr
\le 2\bigl(3e_{\rm nat}(2U+O_K(1))/r\bigr)^r
\ll\ell^{-10},\qquad e_{\rm nat}=\exp(1).
$$

把实际阶乘矩也写成大小 $r$ 的子集之和。指定 $j\le r$ 处全部额外数字，每处至多 $P^e\le y$ 种，理想中国剩余定理合成一类，范数至多 $Ay^r<X$。局部概率正是格点主项。位置选择每步 $O_K(y)$ 种，连差分及余项系数，所有比较总误差

$$
\ll (C_Ky^2)^r(A/X)^{1/n}\ll X^{-1/(2n)},
$$

因为 $2r/(10^5nU)<0.003/n$。恢复高赋值，取事件指示的上确界即得**全赋值向量的总变差 $O(\ell^{-10})$**。因此任意逐处有界于一的双点函数之积，均值等于局部均值之积加同阶误差。截断仅限制素理想范数，保留每个入选素理想的全部重数。

## 2　截断局部极限与完整平方自由密度

本节及下一节取 $A=1,\eta=1$。记 $z_i=z+i$，$F_i$ 可分别选 $\Omega_K(z_i)=\sum v_{\mathfrak p}(z_i)$ 或 $\omega_K(z_i)=\sum1_{v_{\mathfrak p}(z_i)>0}$。下标 $y$ 表示只求和至 $P\le y$。令 $U_y=\log\log y=U-\log(10^5nU)$。

局部赋值对 $(0,0)$ 的质量 $1-2/P$，$(k,0),(0,k)$ 各为 $(1-1/P)P^{-k}$，$k\ge1$。这是因为相邻两端互素。$P=2$ 时不能出现零对。对 $\theta=(s,t)\in[-\pi,\pi]^2$，每处特征函数为

$$
\phi_{\mathfrak p}=1+(e^{is}+e^{it}-2)/P+O(P^{-2}).
$$

余项在原点为零，一阶导数 $O(P^{-2})$，因为 $\sum_{k\ge2}k/P^k\ll P^{-2}$。若 $\phi=\sum q_j e^{iu_j}$，则 $1-|\phi|^2=2\sum_{j<k}q_jq_k(1-\cos(u_j-u_k))$。在 $P\ge5$ 只留零对与两种一次事件，得 $|\phi_{\mathfrak p}|\le\exp(-c|\theta|^2/P)$。故乘积 $\Phi_y$ 受 $C\exp(-cU_y|\theta|^2)$ 控制。原点小邻域内逐项取连续对数，有限小素处用连续性，得

$$
\log\Phi_y=iU_y(s+t)-U_y|\theta|^2/2+O(|\theta|+U_y|\theta|^3).
$$

用 $e^a-e^b=(a-b)\int_0^1 e^{ua+(1-u)b}\,du$ 比较两个指数，仍保留高斯衰减。把频率放大 $\sqrt{U_y}$，$d$ 维误差积分即 $O(U^{-(d+1)/2})$。区间外的高斯尾及第 1 节误差更小。二维用整个方块反演，差值单独沿 $(-t,t)$ 反演。对一切整数 $a,b,m$ 一致有

$$
\Pr(F_{0,y}=a,F_{1,y}=b)
=\frac{\exp(-((a-U_y)^2+(b-U_y)^2)/(2U_y))}{2\pi U_y}+O(U^{-3/2}),
$$
$$
\Pr(F_{1,y}-F_{0,y}=m)
=\frac{\exp(-m^2/(4U_y))}{2\sqrt{\pi U_y}}+O(U^{-1}).
$$

核对常数时先按一维计算。沿差值直线，线性项消失，二次项为 $-U_yt^2$。把频率扩到全实线，乘 $e^{-imt}$ 积分并除以 $2\pi$，得方差 $2U_y$ 的正态密度。若先取联合式再沿 $b-a=m$ 求和，仅凭一致的加法误差还不能在无穷直线上求和。两条公式的中心参数都可换成 $U$，因为一维和二维高斯密度对参数的导数分别一致为 $O(U^{-3/2}),O(U^{-2})$，再乘上 $O(\log U)$ 也够。

**符号和平方自由。** 令 $\lambda_y=(-1)^{\Omega_{K,y}}$。频率 $(\pi,0),(0,\pi),(\pi,\pi)$ 的局部因子依次为 $1-c/P+O(P^{-2})$，$c=2,2,4$。乘积分别 $O((\log y)^{-c})$，展开两个 $(1\pm\lambda_y)/2$，得四种模式各 $1/4+O(\ell^{-1})$。另有完整双平方自由概率

$$
\Pr(\mu_K^2(z)=\mu_K^2(z+1)=1)=\prod_{\mathfrak p}(1-2/P^2)+O(\ell^{-10}).
$$

每个平方排除两个类。若 $P^2\mid Nz_i$ 是由 $\mathfrak p^2\mid(z_i)$ 引起，则 $P^2\ll X$，格点界给该理想整除概率 $\ll1/P^2$。故去掉 $P>y$ 的代价 $\ll1/y$。大素数的一次整除没有这样的可和尾界，这正是完整符号不能照搬的原因。

**完整分布的低频。** 同理单个素幂整除概率 $\ll P^{-k}$，求和得 $\mathbb E(F_i-F_{i,y})\ll\log U$。两套特征函数相差 $\ll(|s|+|t|)\log U$，故完整向量逐坐标减 $U$ 除以 $\sqrt U$ 后趋于两个独立标准正态。差值在 $|t|\le U^{-3/8}$ 上替换的积分误差 $\ll U^{-3/4}\log U$。要使完整差值局部极限误差为 $O(U^{-5/8})$，尚需同阶控制

$$
\sup_m\left|\int_{U^{-3/8}<|t|\le\pi}e^{-imt}\mathbb E e^{it(F_1-F_0)}\,dt\right|.
$$

当两端计重，$t=\pi$ 就是完整 Liouville 相关。单点在积分中测度为零，二者不可互相等同。

## 3　完整 EPS 上界的多尺度筛

只用第 1 节的 $y$，每端最多漏 $O(U)$ 个素因子，逐目标求和会耗光局部极限的节省。改为从较大的截口开始，只有小素部分过重时才降低截口，并让换尺度的概率和目标事件的概率相乘。

### 3.1　指定小素部分

设 $\delta=1/(1000n),\ y_j=X^{2^{-j}}$，选固定 $j_0$ 使 $12\cdot2^{-j_0}<\delta$。给定 $w=y_j,\ j\ge j_0$ 处两端全部精确赋值，记小素部分之积为 $S=\prod_{P\le w}\mathfrak p^{v_{\mathfrak p}(z(z+1))}$，要求 $NS\le X^\delta$。另取仅含 $P>w$ 的 $\mathfrak d$，$N\mathfrak d\le X^\delta$。则

$$
\Pr(\text{所给配置},\ \mathfrak d\mid(z(z+1)))
\ll \Pr_{\rm loc}(\text{所给配置})\,2^{\omega(\mathfrak d)}/N\mathfrak d. \tag{1}
$$

先强制正赋值对应的整除。每个额外素幂只能分配给其中一端，故起始类有 $2^{\omega(\mathfrak d)}$ 个，模 $S\mathfrak d$。在正赋值处再排除下一位的一个数字，零对处排除两个数字。若无可行数字即删去，余下各处排除率 $q_{\mathfrak p}\le2/3$。

按 $(w^{2^{-l-1}},w^{2^{-l}}]$ 分块，$l\ge0$。每块 $\sum q_{\mathfrak p}\le C_K$，生存积至少 $\exp(-3C_K)$。若块内命中 $h$ 个禁类，取 $r_l=2(l+2)$，则 $\sum_{j\le r_l}(-1)^j\binom hj$ 在 $h=0$ 为一，在 $h>0$ 等于 $\binom{h-1}{r_l}\ge0$。各块可相乘。独立模型下每块多算至多 $\mathbb E\binom h{r_l+1}\le C_K^{r_l+1}/(r_l+1)!$，相对损失的乘积有界。

展开后附加模数平方自由，范数至多 $w^{\sum_l r_l2^{-l}}=w^{12}\le X^\delta$，每一模数出现一次，余类数至多其范数。由 Mertens 得 $\sum_{N\mathfrak c\le x}1/N\mathfrak c\le\prod_{P\le x}(1-1/P)^{-1}\ll_K\log(2x)$，理想计数至多 $O_K(x\log(2x))$，结合第 1 节的归一化格误差每起始类合计 $\ll X^{2\delta-1/n}\ell$。生存主项至少 $\gg X^{-2\delta}(\log w)^{-2}$，由 Mertens 及 $q_{\mathfrak p}\le2/P$ 得到。吸收误差，生存积除以 $NS$ 正好等于给定配置的局部概率，故得 (1)。

这里可以逐位核对生存积。某处正赋值为 $k$，强制整除使主项乘 $P^{-k}$，再排除一位乘 $1-1/P$，二者之积就是准确概率。零对处只乘 $1-2/P$。在不同块中选择的素理想不重复，故附加模数唯一决定各块所选子集。模数中的素理想即使原先就整除 $S$，现在也只提高一次幂。最后核算指数，$\sum_{l\ge0}2^{-l}=2$ 且 $\sum_{l\ge0}l2^{-l}=2$，所以 $\sum_l r_l2^{-l}=12$。格误差和主项之比至多常数乘 $X^{4\delta-1/n}\ell^3$，趋于零。

### 3.2　何时必须降低截口

令 $S_j$ 为实际小素部分，$J=\lceil\log_2(U^2)\rceil$，取 $j_0\le j\le J$ 中首个 $NS_j\le X^\delta$ 的 $j$。整个范围内 $\log\log y_j\asymp U$。令 $E$ 为一个指定截断差值或一对指定截断计数，分别写 $d=1,2$。取 $s=1/\log y_j$，局部模型下

$$
\mathbb E_{\rm loc}(NS_j)^s
=\prod_{P\le y_j}\left(1+\frac{2(P^s-1)}{P-P^s}\right)\ll_K1 .
$$

等式由几何级数得到，界用 $P^s-1\ll s\log P$ 和 $\sum_{P\le w}\log P/P\ll_K\log w$，后者可按有理素数分解用 Chebyshev 界。以 $(NS_j)^s$ 加权再归一化，独立性保留，$P\ge5$ 时零对质量仍 $\gg1$，两种一次事件仍各 $\gg1/P$。故第 2 节的模长估计在倾斜前后都给 $\Pr_{\rm loc}(E)\ll U^{-d/2}$。

只看被选中的 $j>j_0$。若 $NS_j>X^{\delta/2}$，求和 (1)，取 $\mathfrak d=(1)$，插入 $(NS_j/X^{\delta/2})^s$，代价至多 $O(e^{-\delta2^j/2}U^{-d/2})$。否则由上一步失败，带 $(y_j,y_{j-1}]$ 内乘积范数超过 $X^{\delta/2}$。逐因子相乘，首次越过此限就停，每因子至多 $X^{\delta/2}$，所得见证 $\mathfrak d$ 满足 (1)。令 $s'=1/\log y_{j-1}$，所有见证的权重和至多

$$
e^{-\delta 2^{j-1}/2}\prod_{y_j<P\le y_{j-1}}\left(1+\frac{2}{P^{1-s'}-1}\right)
\ll e^{-\delta 2^{j-1}/2}.
$$

该带倒数质量有界。由 (1) 还可乘上 $U^{-d/2}$。若一直失败，在 $P\le y_J$ 内同样取见证，直接按整除计数得概率 $\ll e^{-\delta2^J/2}(\log y_J)^2=o(U^{-2})$。此处 Euler 积的额外倾斜损失由上一段的加权估计吸收。

两端范数均 $\ll X$，故每端漏掉至多 $O(2^j)$ 个素因子。首尺度是常数，后续代价 $\sum_j2^{jd}e^{-c_K2^j}<\infty$，得所有充分大实数尺度、所有整数目标的完整上界

$$
\Pr(F_1-F_0=m)\ll U^{-1/2},\qquad
\Pr(F_0=a,F_1=b)\ll U^{-1}.
$$

这包括 Erdős–Pomerance–Sárközy 型等值 $m=0$。高斯整数 $z=x+iy$ 还有 $\Omega_{\mathbb Z}(x^2+y^2)=\Omega_K(z)+\tfrac12\sum_{p\equiv3\bmod4}v_p(x^2+y^2)$。例如 $z=3$，两种计数分别为二与一。不修正的有理计数只把惰性素理想权改为二，这些素理想倒范数和有限，分裂素处足够给出同一模长衰减，尾部个数至多加倍。故完整上界也适用于这对二次型，按表示点计数。

## 4　高斯圆盘的剪切极限和必要频窗

以下 $K=\mathbb Q(i),\ R=\sqrt X$。非零的一有界积性元素函数在四个单位上是 $u^j$，$0\le j<4$。除去 $e^{ij\arg z}$ 后成为理想函数 $f_0$。定义平方距离

$$
D_X(Q,M,T;f_0)=\inf_{\chi,m,t}\sum_{P\le X}
\frac{1-\Re(f_0(\mathfrak p)\overline{\chi(\varpi)}e^{-im\arg\varpi}P^{-it})}{P}.
$$

这里 $(\varpi)=\mathfrak p$，有限乘法角色模 $\mathfrak q$，$N\mathfrak q\le Q$，在不可逆类取零，$m\in\mathbb Z,\ |m|\le M,\ |t|\le T$。须对每个单位 $u$ 有 $\chi(u)u^m=1$，才能任取生成元。若强行要求角频为四的倍数，就会漏掉有限部分抵消单位转角的情形。

### 4.1　先算真实相关

取 $F(z)=e^{im_0\arg z}(Nz)^{it_0}$，$4\mid m_0$。设固定 $\eta\ne0$，$a=|\eta|\sqrt{m_0^2+4t_0^2}/R$。圆盘内删两零点，取 $F(z)\overline{F(z+\eta)}$ 之和除以 $\pi X$，记作 $C_X$。负相位为

$$
m_0\arg(1+\eta/z)+2t_0\log|1+\eta/z|.
$$

在 $|z|>2|\eta|$ 用 $\eta/z$ 代替复对数，单项误差 $\ll_\eta aR/|z|^2$。线性相位的梯度同阶，逐单位格改成面积积分，半径 $k$ 的单位厚度环带遇 $O(k+1)$ 个格胞，总误差 $\ll_\eta aR\log(2R)+R$，其中 $R$ 来自圆周边界。令 $|z|=Rr$，完整角积分是 $2\pi J_0(a/r)$，故

$$
C_X=\Phi(a)+O_\eta((1+a)\log(2R)/R),\qquad
\Phi(a)=2\int_0^1 rJ_0(a/r)\,dr.
$$

扇区只能保留部分角积分。$\Phi(0)=1$。对 $a\ge1$ 代 $u=a/r$ 得 $2a^2\int_a^\infty u^{-3}J_0(u)\,du$。用 [DLMF 10.17](https://dlmf.nist.gov/10.17) 展开，记 $v=u-\pi/4$，

$$
J_0(u)=\sqrt{2/(\pi u)}\bigl(\cos v+(8u)^{-1}\sin v+O(u^{-2})\bigr).
$$

余项绝对积分贡献 $O(a^{-5/2})$。正弦项分部一次、余弦项分部两次，得

$$
\Phi(a)=-2\sqrt{2/\pi}\,a^{-3/2}\sin(a-\pi/4)+O(a^{-5/2}).
$$

若只保留首项再绝对估计，误差会和波峰同阶。

**手算和机器回放的交点。** 位移一，写 $z=x+iy$，$d=x^2+y^2+x$，则 $z\overline{z+1}=d+iy$，$d^2+y^2=Nz\,N(z+1)$。所以纯角模 $4k$ 的相关项恰为 $((d+iy)^4/(d^2+y^2)^2)^k$。共轭点抵消虚部。若每次实部、虚部都向下取整到 $2^{-80}$ 的倍数，设 $\epsilon=2^{-80}$，复误差至多 $2\epsilon$。两次近似值相乘后误差至多 $e_1+e_2+e_1e_2+2\epsilon$，故误差加 $1+2\epsilon$ 至多是两子项各自加 $1+2\epsilon$ 后之积。归纳得总误差不超过 $(1+4\epsilon)^k-1\le8k\epsilon$，这里 $k\le1024$。例如 $X=2500$ 有 $7843$ 个有效点，$m_0=48$，用有效点数作分母，实均值乘 $10^9$ 向下取整为 $452918728$。这个有限检查不能替代对任意大 $a$ 的渐近分析。

### 4.2　还要证明距离真的大

令 $\eta=1,\ Q\le\ell^C$，测试窗和真实频率均至多某个固定幂 $X^C$。若 $|m_0|\ge M+R$ 或 $|t_0|\ge T+R$，则所有比角色至少一项频差达 $R$。对 $Y=\exp(\ell^{3/4})$ 到 $X$ 用第 6 节的带权素理想估计，按 $1/(u\log u)$ 分部求和。非主项总贡献 $\ll e^{-\ell^{.02}}(1+U)$；若角型为零且有限部分平凡，径向频差 $v$ 必有 $|v|\ge R$，连续项 $\int_{\log Y}^{\log X}e^{ivw}\,dw/w\ll1/(R\log Y)$。因这段素理想倒数质量为 $U/4+O(1)$，得 $D_X\ge U/4-O_C(1)$。

假设所有这类相关都满足 $|C_X|\ll e^{-cD_X}+\ell^{-\delta}$，$c,\delta>0$。纯角时取 $B=B_0+2M/R$，纯径向时取 $B=B_0+2T/R$，$B_0$ 为足够大常数。在 $[B,B+2\pi+1]$ 取正弦绝对值接近一的点，角模舍入到四的倍数只改变 $a$ 至多 $2/R$。只需考虑 $B$ 不超过所求下界量级的情形，此时格误差可忽略。比较 $B^{-3/2}$ 与 $\ell^{-\min(\delta,c/4)}$，两窗分别必须满足

$$
M/R,\ T/R\gg\ell^{(2/3)\min(\delta,c/4)} .
$$

即使只要求距离趋于无穷时相关趋于零，两比值也必须都趋于无穷。这是必要条件。另若允许任意大位移，为每个圆盘点 $z\ne0$ 选两两不缔合的素元 $\pi_z$，$N\pi_z>4X$。用中国剩余定理令 $\eta\equiv\pi_z-z\bmod\pi_z^2$。于是 $\pi_z$ 在 $z+\eta$ 恰出现一次，在别点平移像从不出现。把第二端在这些素理想上的值定为 $\overline{F(z)}$，余处为一，完全积性延拓，每一项就都等于一。

**两个容易忽略的量词。** 若同余模数也完全放开，取 $\mathfrak a=(\lceil3R\rceil)$，剩余类一，只有点一，取第二端恒为一，乘 $A/(\pi X)$ 后趋于 $9/\pi$。若导子上限反而被固定在 $Q_0$，取固定素数 $p\equiv1\bmod8$ 且 $p>Q_0$，在 $p$ 上方一支取二次角色。因 $8\mid p-1$，阶四单位是平方，角色与单位相容。两端同取该角色、位移一，完整剩余和是 $-1$。确实，曲线 $v^2=u(u+1)$ 经配方化成 $(2u+1-2v)(2u+1+2v)=1$，有 $p-1$ 个点，减去 $p$ 即得角色和。故圆盘平均趋于 $-1/p$。任何小模角色与它相除后在所选素理想处仍非主，按第 6 节及上述分部求和，距离仍至少 $U/4-O(1)$。

## 5　小周期乘平方自由权及移位高斯素元

令 $D_*=D_X(\ell^{1/125},\ell,\ell;f_0),\ Z=\min(\ell,e^{D_*}),\ W=Z^{1/1000}$。设 $A,N\mathfrak b\le W$，$|g|\le1$ 且模 $\mathfrak b$ 周期。对任意扇区 $I$、任意剩余类，有

$$
\left|\frac{A}{\pi X}
\sum_{\substack{0<Nz\le X,\ \arg z\in I\\ z\equiv\beta\bmod\mathfrak a,\ z\ne-\eta}}
 f(z)g(z+\eta)H(z+\eta)\right|\ll W^{-1}.
$$

$H=1$ 时位移任意，$H=\mu_K^2$ 时 $0<|\eta|\le R$。这里按全盘面积归一化，故扇区可以极窄。

**先看取绝对值能走多远。** 放宽第二端为任意有界于一的权，令 $b(\mathfrak n)=|f_0(\mathfrak n)|$，$\Delta=\sum_{P\le X}(1-b(\mathfrak p))/P$。对第一端按精确素幂分解 $\log N\mathfrak n$，余因子与该素幂互素，取绝对值后可去互素限制。因此

$$
\begin{aligned}
\sum_{N\mathfrak n\le X}b(\mathfrak n)\log N\mathfrak n
&\le\sum_{N\mathfrak c\le X}b(\mathfrak c)
\sum_{P^j\le X/N\mathfrak c}j\log P\\
&\ll X\prod_{P\le X}\left(1+\frac{b(\mathfrak p)}P+O(P^{-2})\right)
\ll X\ell e^{-\Delta}.
\end{aligned}
$$

内和的一次幂用 Chebyshev 界，高次幂的素理想范数至多是上限的平方根，多付对数幂仍够。范数超过 $\sqrt X$ 的项可除以 $\ell/2$，余项直接数点。每个理想有四个生成元，故按上式同样的同余归一化得 $O(A e^{-\Delta})$。另按同余格计数得 $O(1+A/X)$。对 Liouville 而言每个素理想上模长都是一，第一种论证不给节省。接下来必须保留相位。

**单类计算。** 先用 $f_0(z)e^{ik\arg z}$，$|k|\le W^4+3$，全盘取模 $\mathfrak l$ 的一类，$B=N\mathfrak l\le W^6$。把 $(z)$ 中支撑于 $\mathfrak l$ 的全部素幂取出，固定其乘积的一个生成元 $s$，写 $z=sw$。此时 $w$ 对模数可逆，$f_0(z)=f_0(s)f_0(w)$，无需除以可能为零的函数值。条件 $sw\equiv b\bmod\mathfrak l$ 在单位群上若有解 $w_0$，解集就是 $w_0$ 乘以固定 $s$ 的子群。由有限群正交，指示函数的乘法 Fourier 系数绝对值之和为一。对四个缔合元求和后只剩 $\chi(u)u^k=1$ 的角色。

具体地，记有限单位群为 $G$，稳定子群为 $H_s$。对每个在 $H_s$ 上平凡的角色，系数为 $\overline{\chi(w_0)}|H_s|/|G|$，其他为零。恰有 $|G|/|H_s|$ 个非零系数。再按缔合元求和，单位因子形成等比和 $\sum_{j=0}^3(\chi(i)i^k)^j$，其值为四或零。这样既保留了非互素类，也没有对每个角色各自付出一整份误差。

若 $Ns\le\sqrt X$，置 $x=X/Ns$，用 [Kuś 定理 1.1](https://arxiv.org/pdf/2605.19105#page=3) 于 $f_0\chi e^{ik\arg}$ 的理想均值。其界为 $(1+D')e^{-D'}+\log\log x/\log x$ 的常数倍，其中 $D'$ 是到 $(N\cdot)^{it}$、$|t|\le\log x$ 的最小平方距离。取逆角色与负角频，$B\le\ell^{6/1000}\le\ell^{1/125}$，且遗漏的 $x<P\le X$ 倒数质量有界，故 $D'\ge D_*-O(1)$，均值 $\ll Z^{-1/2}$。累加用

$$
\sum_s1/Ns\le B,\quad
\sum_{Ns>\sqrt X}1/Ns\le X^{-1/4}\prod_{\mathfrak p\mid\mathfrak l}(1-P^{-1/2})^{-1}\le X^{-1/4}B^2 .
$$

最后一步可逐个 $P\ge2$ 核对。按 $\pi X$ 归一化的单类界为 $O(BZ^{-1/2}+X^{-1/4}B^2)$。

**恢复原权。** 先把扇区指示同宽 $1/W$ 的光滑概率核卷积，原同余类的边带误差为 $O(W^{-1}+\sqrt{A/X}+A/X)$。系数 $\ll(1+|k|)^{-1}(1+|k|/W)^{-2}$，截到 $W^4$ 一致尾 $\ll W^{-6}$，单位角色最多平移三格。再展开 $\mu_K^2(z+\eta)=\sum_{\mathfrak d^2\mid(z+\eta)}\mu_K(\mathfrak d)$，截到 $N\mathfrak d\le W^2$。非零平移像范数至多 $4X$，每个大平方在此圆盘的非零倍数 $\ll X/(N\mathfrak d)^2$，故损失 $\ll A/W^2$。周期函数拆至多 $W$ 类，三条件合并后 $B\le AW W^4$。计入每次去掉 $-\eta$，余下总量至多常数倍的

$$
A W^3\log(2W)\bigl(W^6 Z^{-1/2}+X^{-1/4}W^{12}+1/X\bigr)\ll W^{-1}.
$$

再把幂次逐一代入。第一项至多 $W^{10-500}\log(2W)$，第二项至多 $X^{-1/4}W^{16}\log(2W)$。由于 $W\le\ell^{1/1000}$，两项都够。若 $W$ 有界，整个和直接计点已够。先做扇区平滑的顺序也有用处，边带只需在原模下计算一次，展开平方自由权和周期权以后逐类估计边带会重复支付误差。

若 $f=\lambda_K$ 或 $\mu_K$，素理想值均为 $-1$。再用第 6 节引理，唯一可能的连续项实部 $\int_{\log Y}^{\log X}\cos(tu)\,du/u$ 下界为 $-O(1)$，因为 $|tu|\le1$ 部分非负，其余分部积分。故 $D_*\ge U/4-O(1)$，允许 $A,N\mathfrak b\le\ell^{1/5000}$，节省 $\ell^{-1/5000}$。由 $(1\pm\lambda_K)/2$ 还可在平移平方自由权下比较完整 Liouville 的两种符号。

**第一端换成素元。** 每个缔合元分别计数，$0<|\eta|\le R$，对任意固定 $B_0>0$，

$$
\frac1{4X}\sum_{\substack{\varpi\ \text{高斯素元},\ N\varpi\le X\\\varpi+\eta\ne0}}
\log(N\varpi)\mu_K^2(\varpi+\eta)
=\prod_{\mathfrak p\nmid(\eta)}\left(1-\frac1{P(P-1)}\right)+O_{B_0}(\ell^{-B_0}).
$$

平方展开截到 $T=\ell^{B_0+3}$，同样的全盘倍数界给尾 $O(\ell/T)$。若 $(\mathfrak d,(\eta))=1$，由 [Mitsui 定理，Kai 定理 1.2.1](https://arxiv.org/pdf/2209.11816#page=2) 对模 $\mathfrak d^2$ 的可逆类 $-\eta$ 计数，带对数权主项为 $4X/\varphi_K(\mathfrak d^2)$，误差可省任意对数幂。若不互素，取一个公共素理想，素元只能生成它，每项共费 $O(\ell)$，去掉零平移像也至多如此。最后 $\varphi_K$ 表示可逆类数，$1/\varphi_K(\mathfrak d^2)\ll\log(2N\mathfrak d)/(N\mathfrak d)^2$ 由 Mertens 得到，补齐主项尾费 $O(\log(2T)/T)$。对每个理想任取一个代表会改变平移条件。


## 6　混合角色的素理想和

给前两节补上统一的解析输入，后面估计稀疏频率时还要用到更长的素数段。写 $\xi((z))=\chi(z)e^{ib\arg z}$，单位相容，$N\mathfrak q\le\ell^C$，$|b|,|v|\le X^C$。只有 $b=0$ 且 $\chi$ 主时令 $\delta_\xi=1$，其余为零。取 $(a,h)=(.75,.02)$ 或 $(.91,.14)$。在 $\exp(\ell^a)\le x\le3X$ 上有

$$
\sum_{P\le x}\xi(\mathfrak p)P^{iv}\log P
=\delta_\xi\int_1^x u^{iv}\,du+O_C(xe^{-\ell^h}). \tag{2}
$$

**小频率。** 令 $H=\exp(10\ell^h)$。当 $\max(|b|,|v|)\le10H$，取第 5 节的 Mitsui 定理，扇区切成张角至多 $\pi$ 的凸域，开闭边界差至多 $O(\sqrt x\log x)$。在 $[\sqrt x,x]$ 先按角度再按范数分部求和，累积损失 $\ll\ell^C(1+|b|)(1+|v|)$，仍被 $\exp(-c\sqrt{\log x})$ 吸收。小于 $\sqrt x$ 直接计数。四个缔合元合成一个理想，有限角色求和及角积分都只留下平凡分量。

**大频率。** 采用 [Coleman 定理 2](https://doi.org/10.1112/S0025579300013000)，参见 [Khale 等定理 2.5](https://arxiv.org/pdf/2008.09677#page=10)。令 $g$ 是模 $\mathfrak q$ 等于一的单位数。相容性给 $g\mid b$，在单位的剩余像上 $u\mapsto u^{-g}$ 定义良好。逐个加入生成元、取相应次数的根，可延拓到有限可逆群。乘 $e^{ig\arg z}$ 得一个角型生成角色，故 $\xi$ 的自由角指标为 $b/g$，剩下的是有限射线类角色。这里 $1\le g\le4$，不用先将距离中的相位取四次幂。

对 $L(s-iv,\xi)$，$|\Im s|\le H+1$，令 $V=\max(|b/g|,|\Im s-v|)$。无零宽度至少为常数乘
$\max(\log(2N\mathfrak q),(\log V)^{2/3}(\log\log V)^{1/3})^{-1}$。可能的实零和主极点只在角型零时出现，此时平移后的纵坐标绝对值很大。取 $d=c_C\ell^{-2/3}U^{-1/3}$，使矩形左至 $1-4d$ 仍无零。

用单位格角向计数再分部，得 $\sum_{N\mathfrak a\le u}\xi(\mathfrak a)=c_\xi u+O((1+|b|)N\mathfrak q\sqrt u)$，非平凡型 $c_\xi=0$。对这个和作 Mellin 积分，主项为 $c_\xi s/(s-1)$，余项在 $\sigma>1/2$ 至多常数乘 $|s|(1+|b|)N\mathfrak q/(\sigma-1/2)$。所以以 $1+2d+i\tau$ 为心、半径 $4d$ 的圆盘上，平移后 $\log |L|\ll_C\ell$。中心由 Euler 积控制解析对数，减中心值记 $G$，令 $B$ 是 $\ell$ 的足够大常数倍，对 $G/(2B-G)$ 用 Schwarz 引理。在半径 $7d/2$ 内得 $|G|\ll B$，再缩到 $3d$ 用 Cauchy，得对数导数 $\ll_C\ell/d$。

令 $\rho=e^{-3\ell^h}$，平滑权在 $[0,1]$ 为一，在 $1+\rho$ 以后为零。分部积分给 Mellin 变换界 $\ll_j(1+|s|)^{-1}(1+\rho|s|)^{-j}$。对 $-L'/L(s-iv,\xi)$ 从 $1+1/\log x$ 作反演，截高 $H$，移到 $1-d$。水平边与初始尾共 $\ll x\ell^{O(1)}(\rho H)^{-4}$，新竖边 $\ll x\ell^{O(1)}e^{-d\log x}$。两组参数均满足 $a-2/3>h$。撤去光滑只需 $O((\rho x+\sqrt x)\log x)$，去高次素幂再付 $O(\sqrt x\log^2x)$。若有连续主项则其模 $\ll x/H$。这就证明了 (2)。

## 7　二维短盒定理和失败的无条件原式

写 $e(t)=e^{2\pi it}$。令 $B$ 为面积一的固定有界 Lipschitz 域，$Y=\sqrt D$，$D\le X$。取充分大的 $L\le\ell^{1/100000}$，定义

$$
W=L^{30}R/Y,\qquad M_*=2W+10\ell,\qquad
A_\gamma(v)=D^{-1}\sum_{z\in(v+YB)\cap\mathbb Z[i]}f(z)e(\Re(\gamma z)).
$$

**结论。** 设 $f$ 积性、$|f|\le1$，令 $f(0)=0$。若 $D\ge\exp(L^{.99})$ 且第 4 节的 $D_X(L^4,M_*,M_*;f_0)\ge40\log L$，则

$$
\mathcal E=\sup_{\gamma\in\mathbb C/\mathbb Z[i]}
\frac1{\pi X}\int_{|v|\le R}|A_\gamma(v)|\,d^2v\ll_B L^{-.91}. \tag{3}
$$

这个上确界在积分外。零相位只需检验模一。若不在任何 $Nq\le L^4,\ |\gamma-a/q|\le L^4/Y$ 的主弧内，完全不需距离条件，界为 $O_B(L^{-.97}\log L)$；若 $D\ge\exp(L^{.995})$，小弧界改成 $O_B(L^{-.99}\log L)$。

零相位下令 $c_X=(\pi X)^{-1}\sum_{Nz\le X}f(z)$。非平凡单位型的和为零，平凡型由 Kuś 定理给 $c_X\ll L^{-18}$。由 $|A_0|\ll_B1$ 得

$$
(\pi X)^{-1}\int_{|v|\le R}|A_0(v)-c_X|^2\,d^2v\ll_B L^{-.91}.
$$

对于 $\lambda_K,\mu_K$，由 (2) 和第 5 节的余弦积分，距离至少 $U/4-O(1)$。所以任取 $D\to\infty$，可取 $L=\min(\ell^{1/100000},(\log D)^{1/.99})$，两结论均为 $o(1)$。若用半径 $Y$ 的圆，面积为 $\pi D$，作减均值比较时要改分母。

**为什么不能删距离？** 恒等一排除了无条件的未减均值衰减。取 $f(z)=e^{4i\arg z}$，全盘均值由角积分为 $O(R^{-1})$，但在 $\epsilon R\le|v|\le R$ 上，梯度和盒边界给
$A_0(v)=f(v)+O_B(Y/(\epsilon R)+1/Y)$。当 $Y\to\infty,\ Y=o(R)$ 时，先固定再缩小 $\epsilon$，减均值后的均方趋于一。纯径向 $N^{it}$ 的全盘平均除以 $X^{it}$ 后趋于 $1/(1+it)$，固定非零 $t$ 也会留下偏差。只挖去 $(m,t)=(0,0)$ 不够。

## 8　极坐标反演和两种稀疏均方

### 8.1　带宽的乘积

令 $u=\log(Nz/x),\theta=\arg z$，则 $d^2z=(x/2)e^u\,du\,d\theta$。有限测度 $\nu$ 的变换取 $\int e^{i(m\theta+tu)}d\nu$。先按角度取 Fourier 级数，再对直线用 Plancherel，得到

$$
\|k*\nu\|_2^2=(2\pi)^{-2}\sum_{m\in\mathbb Z}\int_{\mathbb R}
|\widehat k(m,t)\widehat\nu(m,t)|^2\,dt.
$$

矩形概率核两方向给 $\operatorname{sinc}(m\Delta\theta/2)$ 和 $\operatorname{sinc}(t\Delta u/2)$，其中 $\operatorname{sinc}x=\sin x/x$。在 $r\asymp R$，径厚 $Y$、角宽 $Y/R$ 时，$\Delta u=2\log(1+Y/r)\asymp Y/R$，两个带宽均为 $R/Y$ 量级，乘积 $X/D$。矩形核有尾，后面用光滑核控制。

记 $\psi_{m,t}(z)=e^{im\arg z}(Nz)^{it}$。在 $Nz\asymp Z$ 上有

$$
\sum_{|m|\le M}\int_{-T}^T\left|\sum_z a_z\psi_{m,t}(z)\right|^2dt
\ll(M+\sqrt Z)(T+\sqrt Z)\sum_z|a_z|^2. \tag{4}
$$

用高斯权放大矩形。展开后径向变换给 $T e^{-cT^2\log^2(Nz/Nw)}$，角向周期化给 $M\sum_j e^{-cM^2(\arg z-\arg w+2\pi j)^2}$，省去常数。每个 $1/M$ 乘 $1/T$ 的极坐标小块细分到两边不超过 $1/\sqrt Z$，每片原像直径有界，至多含 $O((1+\sqrt Z/M)(1+\sqrt Z/T))$ 个点。按高斯衰减求行和，再用 $2|a_za_w|\le|a_z|^2+|a_w|^2$。每个 $(m,[j,j+1))$ 只取一点的抽样和亦然，先去 $Z^{it}$，导数只多 $i\log(Nz/Z)$，再用单位区间的 $\sup|F|^2\ll\int(|F|^2+|F'|^2)$。取理想代表及 $m=4k$ 即得理想版。

### 8.2　长余因子

以下样本每个单位格至多一点，$|m|,|t|\le3\sqrt X$。若样本数不超过 $X^{.02}$，$X^{.95}\le Z\le X^{1.05}$，则 (4) 的右侧可换成 $CZ\sum|a_z|^2$。取光滑径向权 $w$，在环上为一，紧支撑且远离零。看向量 $Z^{-1/2}\sqrt{w(z/\sqrt Z)}\psi_{m,t}(z)$ 的 Gram 矩阵。行和有界时，对任意系数展开线性组合的范数平方可得算子范数有界，取伴随即得所求。

对频差 $(b,v)$ 令 $\rho=(b^2+4v^2)^{1/2}$。将光滑函数周期化并展开，矩阵元除去常相位为

$$
\sum_{k\in\mathbb Z^2}\int w(u)
\exp(i[b\arg u+v\log|u|^2-2\pi\sqrt Z k\cdot u])\,d^2u .
$$

当 $\sqrt Z|k|>C\rho$，沿 $k$ 反复分部得 $O_A((\sqrt Z|k|)^{-A})$。若 $\rho<X^{.2}$ 只剩零项，角积分和径向两次分部给 $O(1_{b=0}(1+|v|)^{-2})$，逐行可和。若 $\rho\ge X^{.2}$，把相位写为 $\rho(\phi(u)-h\cdot u)$。梯度 $\nabla\phi$ 是 $u/|u|^2$ 经正交矩阵 $(2vI+bJ)/\rho$ 旋转，$J$ 代表九十度旋转。反演在环上双 Lipschitz，故 $|\nabla\phi-h|\le r$ 的面积 $\ll r^2$。光滑切掉 $r=\rho^{-1/2}$ 的部分，余下用 $(\nabla\phi-h)/|\nabla\phi-h|^2$ 作一次分部，导数界为梯度差模的负二次方。二进壳每层 $O(1/\rho)$，过渡带再付 $O(1/\rho)$。至多 $O(1+\rho^2/Z)\ll X^{.05}$ 个频率需此估计，每个矩阵元总计 $O(X^{-.14})$，乘 $X^{.02}$ 仍小。

### 8.3　长素理想段

样本数改成 $\le\exp(\ell^{.11})$，且 $4\mid m$。取 $\ell^{.92}\le\log P\le2\ell^{.95}$，每理想取一个生成元。对 $|a_{\mathfrak p}|\le1$，

$$
\sum_{s\in S}\left|P^{-1}\sum_{P\le N\mathfrak p<2P}
 a_{\mathfrak p}\psi_s(\varpi)\right|^2\ll(\log P)^{-2}. \tag{5}
$$

把向量改成 $\sqrt{w(N\mathfrak p/P)\log(N\mathfrak p)/N\mathfrak p}\,\psi_s(\varpi)$，$w$ 支撑于 $(1/2,3)$，在 $[1,2]$ 为一。由 (2) 第二组参数，频差矩阵元是 $1_{b=0}\int w(u/P)u^{iv}\,du/u+O(e^{-\ell^{.14}})$。径向振荡已包含在 (2)，分部时不再损失 $|v|$。主项衰减同上，误差可乘样本数。输入向量平方和为 $P^{-2}\sum |a_{\mathfrak p}|^2N\mathfrak p/\log(N\mathfrak p)\ll(\log P)^{-2}$，得到 (5)。若 $m$ 同余于一个固定的模四剩余，先把该固定部分并入系数。


## 9　从素理想分带到环上多项式

在总面积 $X$ 上先删掉没有首带素因子的元素，这一步只做一次。第 3 节的分块 Bonferroni 用于单个变量，在 $e^A\le P\le e^B$ 禁掉零类，其他素处不筛。若 $x\ge X^{.8},1\le A\le B\le\ell^{.96}$，则 $e^{12B}\le x^\delta$（充分大时），生存积 $\ll A/B$，故 $0<Nz\le Cx$ 中漏带元素 $\ll_C xA/B$。

令 $\mathcal I_j$ 由 $A_j\le\log P\le B_j$ 给出，$\omega_j$ 只计带内不同素理想，$h_j=1_{\omega_j>0}$。参数定为

$$
\begin{aligned}
&A_1=L^{.05},\qquad B_1=L^{.96},\\
&A_j=L^{200\cdot3^{j-2}},\qquad B_j=A_j^2\quad(j\ge2),\\
&J=\max\{j\ge2:B_j\le\ell^{.6}\},\\
&A_*=\ell^{.92},\qquad B_*=\ell^{.92}L^{100}\le\ell^{.921}.
\end{aligned}
$$

$L\le\ell^{1/100000}$ 保证 $J$ 存在。$B_{J+1}=A_J^6$ 给 $A_J>\ell^{.1}$。首带漏点代价 $L^{-.91}$，若等到均方里才删，开根号只剩 $L^{-.455}$，达不到所求。

### 9.1　环上目标和精确分离

对 $X/L^{120}\le x\le CX$、$N\mathfrak q\le L^4$、模 $\mathfrak q$ 的乘法角色 $\chi$、固定光滑紧支撑 $\Phi$（支撑在正半轴），要证在 $\mathcal R=\{|m|,|t|\le W\}$ 上

$$
F(s)=x^{-1}\sum_{z\ne0} f(z)\chi(z)h_1(z)\Phi(Nz/x)\psi_s(z),
\qquad \|F\|_{L^2(\mathcal R)}\ll L^{-15}. \tag{6}
$$

只需第 7 节对这个模数的距离条件。$W^2\le x$，故 (4) 对归一化多项式付常数。任选一带 $j$ 重新表示同一个 $F$。若 $j\ne1$，插入 $h_j$，漏点在 (4) 中损失 $\ll\sqrt{A_j/B_j}$，所有普通后续带合计 $\ll L^{-100}$，末带 $\ll L^{-50}$。这里没有强加之前每一带的命中条件。

对入选素理想定一个生成元 $\varpi$，写 $z=\varpi w$。若无该带平方因子，则

$$
h_j(z)=\sum_{\mathfrak p\in\mathcal I_j,\,\mathfrak p\mid(z)}
 \frac{1}{1+\omega_j(w)}.
$$

有平方时右边至多一，替换 $f(z)$ 为 $f(\varpi)f(w)$ 后的和仍至多一。例外元素 $\ll xe^{-A_j}$ 个，均方范数代价 $O(e^{-A_j/2})$。设 $h^{(1)}=1$，其余 $h^{(j)}=h_1$。不同带不交，所以后续带素因子不影响 $h_1$。

将当前带切到范数二进块 $[P,2P)$，记 $Z=x/P$。为防止乘积支撑破坏分离，取 $\zeta$ 光滑支撑于 $(-1,2)$ 且在 $[0,\log2]$ 为一，把 $\zeta(u)\Phi(e^u v)$ 按周期四展开为 $\sum_r c_r(v)e^{i\pi ru/2}$。系数和关于 $v$ 的一阶导数都 $\ll_N(1+|r|)^{-N}$，支撑于固定正紧区间。代 $u=\log(N\mathfrak p/P),v=Nw/Z$ 得每块恰为 $\sum_r P_rQ_r$，其中

$$
P_r(s)=\frac1P\sum_{\mathfrak p\text{ 在块内}}
 f(\varpi)\chi(\varpi)(N\mathfrak p/P)^{i\pi r/2}\psi_s(\varpi),
$$
$$
Q_r(s)=\frac1Z\sum_{w\ne0}
\frac{f(w)\chi(w)h^{(j)}(w)c_r(Nw/Z)}{1+\omega_j(w)}\psi_s(w).
$$

这里用到 $\psi_s(\varpi w)=\psi_s(\varpi)\psi_s(w)$。若直接在加法相位上做这一步，$e(\Re(\gamma\varpi w))$ 中的频率会变成 $\varpi\gamma$，不能分离。对普通带，(4) 给 $\|Q_r\|_2\ll_N(1+|r|)^{-N}(1+W/\sqrt Z)$，括号 $\le1+\sqrt P$。取 $N=500$，删去 $|r|>P^{.01}$ 代价 $\ll P^{-3}$。保留的每个 $r$ 都要参加大值判别，只测 $r=0$ 会漏掉径向平移。

### 9.2　首次小值和上一带的放大

对 $1\le j\le J$ 令 $\alpha_j=(2-1/j)/1000$。称某频点在第 $j$ 带小，若每块每个保留的 $r$ 都有 $|P_r|\le P^{-\alpha_j}$。将频面按首次小值划分，另留一个全都不小的集合 $\mathcal U$。

首带时 $W^2\ll x/P$，因 $L^{180}\exp(L^{.96})=o(D)$。所以 $\|Q_r\|_2$ 除模式衰减只付常数，求和 $\sum P^{-\alpha_1}\ll e^{-cA_1}$。后续带 $P$ 可能远大于 $D$，直接做会亏 $\sqrt{P/D}$。这时前一带有一块 $[H,2H)$ 和一个模式 $b$，相应多项式 $H_b$ 满足 $|H_b|>H^{-\alpha_{j-1}}$。取 $k=\lceil\log P/\log H\rceil$，得到 $ZH^k\ge x$，于是可用 (4) 估计放大后的长多项式。

具体地，$H_b^k Q_r$ 支撑在 $[cZH^k,C2^kZH^k]$。固定乘积元素后，每个有序素理想组至多确定一个余因子，系数上界是
$C_N(1+|r|)^{-N}\omega_{[H,2H)}(z)^k/(ZH^k)$。
展开 $2k$ 次方，同素位置分组至多 $(2k)^{2k}$ 种。不同素理想的乘积范数为 $d$ 时，在 $0<Nz\le V$ 有 $\ll V/d$ 个倍数，而块内倒数和有界，故

$$
\sum_{0<Nz\le V}\omega_{[H,2H)}(z)^{2k}\ll V(Ck)^{2k}.
$$

每个二进环用 (4)，$W^2$ 不超过起始长度，末端多出的 $2^k$ 和环数 $O(k+1)$ 可以并入指数。得
$\|H_b^kQ_r\|_2\ll_N(1+|r|)^{-N}e^{Ck\log(2k)}$。
同理没有余因子时，若 $H^k\ge X$，对每单位格至多一点的样本有 $\sum |H_b|^{2k}\le e^{Ck\log(2k)}$。

原块在交集上的范数至多

$$
C_N(1+|r|)^{-N}P^{-\alpha_j}H^{k\alpha_{j-1}}e^{Ck\log(2k)} .
$$

设 $p=\log P,\ h=\log H,\ d_j=\alpha_j-\alpha_{j-1}=1/(1000j(j-1))$。因 $kh<p+h$，连前一带所有块和模式数 $O((1+B_{j-1})e^{.01B_{j-1}})$，对数损失在 $-d_jp$ 外至多
$O(B_{j-1}+p\log(2B_j)/A_{j-1})$。在 $j=2$，两项分别除以 $p$ 得 $O(L^{.96-200})$、$O(\log L/L^{.05})$；之后 $A_j=A_{j-1}^3$，损失比 $d_j/2$ 小且对 $j$ 一致。求和 $\sum_{j\ge2}(1+B_j)e^{-d_j A_j/4}\ll L^{-100}$。各带的表示误差在整块频面只计一次。

### 9.3　没有小值的集合

在最后普通带 $J$，每个大值块和模式在每个有关单位格取一点。取 $k=\lceil\ell/\log P\rceil\ll\ell^{.9}$，刚才的抽样矩界给格数至多
$\exp(2\alpha_J(\ell+\log P)+O(k\log(2k)))$。块与模式选择数 $\le\exp(O(\ell^{.6}))$，合并后 $\mathcal U$ 至多遇 $X^{.02}$ 个格。要由样本转回积分，每格取接近该格有关子集上确界的点即可，长度不超过一。

在 $\mathcal U$ 用末带 $*$ 分解，此时 $Z=X^{1-o(1)}$。第 8.2 节给 $\|Q_r\|_{L^2(\mathcal U)}\ll_N(1+|r|)^{-N}$，丢 $|r|>\ell^{10}$ 的总损失 $\ll\ell^{-20}$。每块每模式上 $|P_r|\le\ell^{-10}$ 的部分总计 $\ll\ell^{-9}$。余下每一固定块和模式再用 $k=\lceil\ell/\log P\rceil\ll\ell^{.08}$ 次幂，格数 $\le\exp(O(\ell^{.08}\log\ell))\le\exp(\ell^{.11})$。这里二进剖分从 $\exp(A_*)$ 开始。$Q_r$ 的单位和强制 $\chi(u)u^{j_f+m}=1$，$j_f$ 是原单位指数，故 $m$ 只剩一个模四类；(5) 给 $\|P_r\|_2\ll1/\log P$。

现在只需 $Q_r$ 的点值。写

$$
(1+\omega_*(w))^{-1}=\int_0^1 a^{\omega_*(w)}\,da,\qquad
h_1=1-1_{\omega_1=0}.
$$

于是去掉光滑权并合并缔合元后，只有两个积性理想函数。它们的素理想值由 $f_0\chi e^{i(j_f+m)\arg}N^{it}$ 再乘 $[0,1]$ 中的数得到。对 $0\le a\le1,|z|\le1$，$1-a\Re z\ge(1-\Re z)/2$。在 $x'\asymp Z$ 用 Kuś 定理，所测频率为 $-j_f-m$ 和 $v-t$，$|v|\le\log x'$，有限部分是逆角色，均在第 7 节范围。$x'\ge X^{.95}$，故距离至少 $20\log L-O(1)$。对 $c_r$ 分部求和给

$$
|Q_r|\ll_N(1+|r|)^{-N}L^{-19}.
$$

对每个块把这个点值乘 (5) 开根后的界，合计 $\ll L^{-19}(1+\log(B_*/A_*))\ll L^{-19}\log L$。若把 $B_*$ 固定取为 $\ell^{.95}$，就会损失 $\log\ell$，对缓慢增大的 $L$ 不够。至此 (6) 得证。

## 10　从频面回到短盒

### 10.1　主弧与非互素类

固定 $\gamma$，用支撑于圆盘的 $|b(v)|\le1$ 对偶化模均值。选择局部和相位的共轭即取到模。交换求和积分，除常数 $1/\pi$，目标成为

$$
X^{-1}\sum_z f(z)e(\Re(\gamma z))V(z),\qquad
V(z)=Y^{-2}\int b(v)1_{YB}(z-v)\,d^2v .
$$

$|V|\le1$，支撑 $|z|\le C_B R$，平移 $h$ 后域的对称差面积 $\ll_B Y|h|$，故 Lipschitz 常数 $\ll_B1/Y$。若 $\gamma=a/q+\beta$ 在主弧，把 $\beta$ 的相位并入 $V$，常数增至 $O_B(L^4/Y)$。先按第 9 节删首带漏点。写 $z=sw$，$s$ 为 $(q)$ 支撑部分的固定生成元，$(w,q)=1$。有 $h_1(z)=h_1(w)$，且

$$
\sum_{Ns>L^{100}}(Ns)^{-1}
\le L^{-50}\prod_{\mathfrak p\mid(q)}(1-P^{-1/2})^{-1}
\le L^{-50}(Nq)^2 .
$$

每个剩余 $s$ 在模 $q$ 的可逆群上展开 $e(\Re(asw/q))=\sum_\chi d_\chi(s)\chi(w)$。系数就是该相位乘 $\overline\chi$ 的群均值，Parseval 给 $\sum|d_\chi|\le\sqrt{Nq}\le L^2$。先在原和中光滑去掉 $Nz<X/L^4$ 的核心区，代价 $\ll L^{-4}$。取光滑递减函数 $\rho$ 在一以前为一、二以后为零，按 $T=X/L^4,2X/L^4,\ldots,O_B(X)$ 用 $\rho(Nz/T)-\rho(2Nz/T)$ 望远镜分解，令 $x=T/Ns$，落入 (6) 的尺度。

把 (6) 中每个系数质量放到 $(\log(Nw/x),\arg w)$。所得测度总变差有界。与宽度 $\delta=Y/(RL^{20})$ 的两向光滑概率核卷积，配对 $V(sw)$ 的变化至多
$O(\sqrt x |s|L^4\delta/Y)=O_B(L^{-16})$。极坐标在固定环上导数有界，测试函数限制到稍大的环后 $L^2$ 范数也有界。第 8 节 Parseval 低频用 (6)，高频在最大频率约 $2^j W$ 的壳上由 (4) 和光滑衰减得范数

$$
\ll_N(1+2^jW/\sqrt x)(1+2^j\delta W)^{-N}.
$$

$\delta W=L^{10}$，$W^2\le x$，取 $N=4$ 可和。故配对 $\ll L^{-15}$。恢复 $x/X$ 权，先按 $T$ 几何求和，再计角色和 $\sum_s1/Ns\le Nq$，共 $O_B(L^{-15+2+4})$。加上漏点便得 (3) 的主弧部分。零相位只要 $q=1$。

### 10.2　小弧直接估计

取 $\sigma=.99$ 对应 $\log D\ge L^{.995}$，或 $\sigma=.97$ 对应 $\log D\ge L^{.99}$。素理想带 $L^{10}\le N\mathfrak p\le\exp(L^\sigma)$ 漏点 $\ll X L^{-\sigma}\log L$。平方因子代价 $\ll XL^{-10}$。在块 $P$，Ramaré 分解后考察

$$
S_P=X^{-1}\sum_{w\ne0}\frac{f(w)}{1+\omega_{\rm band}(w)}
\sum_{\mathfrak p\text{ 在块内}}f(\varpi)e(\Re(\gamma\varpi w))V(\varpi w).
$$

只有 $O_B(X/P)$ 个 $w$。对它做 Cauchy，平方非负可把外和补到全格。令 $h=\varpi-\varpi'$，内和权 $V(\varpi w)\overline{V(\varpi'w)}$，平移 $1$ 或 $i$ 改变每项 $O_B(\sqrt P/Y)$，选模一距离较大的坐标。相减后用 $|1-e(t)|\gg\operatorname{dist}(t,\mathbb Z)$，与平凡界取小。每个 $h$ 至多 $O(P)$ 对，得到

$$
|S_P|^2\ll_B P^{-1}\sum_{|h|\le3\sqrt P}
\min\left(1,\frac{\sqrt P}{Y\|\gamma h\|_{\mathbb C/\mathbb Z[i]}}\right).
$$

零分母取一。取 $n=\lfloor\sqrt Y\rfloor$，将 $(n+1)^2$ 个 $\gamma(j+ik)$ 的小数部分投入 $n^2$ 个方格，作差并约分得 $|q|\ll\sqrt Y,\ |\beta|=|\gamma-a/q|\ll1/(|q|\sqrt Y)$。若 $q\nmid h$，有理部分距离 $\ge1/|q|$，扰动 $\le1/(2|q|)$，总贡献 $O(\sqrt{P/Y})$。若 $q\mid h$ 且 $Nq>L^4$，直接计数得 $O(1/P+L^{-4})$。否则小弧保证 $|\beta|Y>L^4$，又 $|\beta h|<1/2$，故零项给 $1/P$，余项用 $\sum_{0<|h|\le3\sqrt P}1/|h|\ll\sqrt P$ 得 $O(L^{-4})$。所以 $|S_P|\ll_B L^{-2}$，块数 $O(L^\sigma)$，漏点主导，证毕。

### 10.3　极坐标短格和双点问题

取 $R/2\le r\le R,\ 0\le\phi<2\pi$，平均测度正比 $r\,dr\,d\phi$。局部区域是 $[r,r+Y)\times[\phi,\phi+Y/R)$ 的极坐标像，按实际面积 $(rY+Y^2/2)Y/R$ 归一。半径 $\rho$、角 $\theta$ 的点看见的中心为 $[\rho-Y,\rho]\times[\theta-Y/R,\theta]$ 与参数域相交。提出 $1/X$ 后密度 $\ll R/D$，参数面积 $\le D/R$。点移动 $h\le R/8$ 时两个方向变化至多 $h,O(h/R)$，对称差 $\ll hY/R$，故仍得有界且 Lipschitz 常数 $O(1/Y)$ 的对偶权。以上证明全部适用。

再看对称伸缩图中的一片。取 $H=1+N\eta,\eta\ne0$，$D\ge\exp(L^{.995})$。对范数在 $[D,2D)$ 且没有范数 $\le w=\exp(L^{.99})$ 素因子的标签作和 $B_0=\sum_z a_z e(\Re(\gamma\eta z))/Nz$，$|a_z|\le1$。第四矩正交后只需筛 $z_1,z_2,z_3,z_1+z_2-z_3$，任两形式有单位子式，禁率 $4/P+O(P^{-2})$，全一向量可行。偶阶 $k=2\lceil500\log L\rceil$ 的 Bonferroni 尾 $\le(5e\log L/(k+1))^{k+1}$，所有展开项和余类合计 $\exp(O(k\log w))=D^{o(1)}$，每个三元类的计数误差 $O(D^{5/2})$。除以 $D^4$，结合单变量同法得 $\int|B_0|^4\ll D^{-1}L^{-3.96}$、$\|B_0\|_\infty\ll L^{-.99}$。取 $F_v=DA_\gamma(v)$，$G_v$ 支撑 $O(HD)$ 个不同格点且系数模至多一。小于 $L^{-1.05}$ 的部分用 Parseval，其余集合测度 $\ll D^{-1}L^{.24}$，故

$$
D^{-1}\mathbb E_v\int|B_0 F_v G_v|
\ll\sqrt H L^{-1.05}+HL^{-.75}\mathcal E
\ll\sqrt H L^{-1.05}+HL^{-1.66}
$$

在 (3) 假设下成立。还需把真实双点相关接到这些积分上。一步 $z\mapsto z+\eta d$ 只有在 $d\mid z$ 时能同除，普通积性还要检查两端余因子互素。重复访问同一剩余类时 $(1_{\mathfrak p\mid z}-1/P)^2$ 的均值为 $P^{-1}(1-P^{-1})$，不会消失。带复相位闭词的重复访问总量、稀有点删除代价和非回溯算子矩界仍缺。不能据 (3) 宣称已证一般固定移位 Elliott 或 Chowla。

## 11　纸笔复核数值的入口

[脚本](scripts/verify.py) 与[日志](scripts/verify.log)保留原来的整除重叠、有限图、单位与非主理想检查。新增三项如下。

* 极坐标实验在 $R/2\le|z|<R$ 以径厚 $Y$ 分环，每八分圆按较小与较大坐标绝对值之比步长 $Y/R$ 划分。计数 $n_c$、符号和 $s_c$、去零圆盘均值 $a$，用分数计算 $\sum n_c(s_c/n_c-a)^2/\sum n_c$。这是格点加权离散实验，和第 10.3 节的移动中心测度有别。
* 方盒中心在 $[-R/2,R/2)^2$，偶边长 $Y$ 使每个单位中心格内除零测边界以外内容不变。按 $x-3y$ 模 127 分组得符号和 $b_j$。对 $\gamma=k(1+3i)/127$ 的 $1\le k\le126$，平方模之和精确为 $127\sum b_j^2-(\sum b_j)^2$。先除以 $126Y^4$ 再对中心平均。对 $k=1$ 枚举 $1\le Nq\le16$，用 $(1+3i)q$ 模 127 的最短代表范数除以 $127^2Nq$，最小值 $10/16129$。这只检验有限小分母分离，不声称进入定理的渐近小弧范围。
* 混合均方取一象限代表，系数为 Liouville。展开后每对的积分核是 $2T\operatorname{sinc}(T\log(Nz/Nw))(1+2\sum_{k=1}^M\cos(4k(\arg z-\arg w)))$。与原式的 512 段 Simpson 积分交叉核对，三组相对差均小于 $10^{-7}$。在 $(Z,M,T)=(64,4,4),(144,8,8),(256,12,12)$ 时，除以 (4) 的右侧去常数后分别约为 $0.89339472,1.00005886,0.90079953$。这是浮点诊断，(4) 并未声称常数为一。

| $R,Y$ | 极格方差约值 | 方盒零频二阶矩 | 非零 $k$ 平均二阶矩 |
|---|---:|---:|---:|
| 32,4 | 0.120888286 | 929/16384 | 505427/8257536 |
| 64,8 | 0.022387870 | 6939/524288 | 8166595/528482304 |
| 64,16 | 0.006466811 | 2277/1048576 | 1604999/402653184 |

方法对照见 [MR 的多尺度短区间方法](https://doi.org/10.4007/annals.2016.183.3.6)、[MRT 定理 1.7 与附录 A](https://arxiv.org/pdf/1503.05121v3)、[Järviniemi–Teräväinen 的窄扇区估计](https://arxiv.org/abs/2303.05822)。上文两频率同时截断和稀疏矩阵估计均在纸面上展开。有限数值回放没有验证外部定理，也没有做 Lean 形式化。
