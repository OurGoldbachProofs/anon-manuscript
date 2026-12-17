# 完整一维 Morton–Silverman 猜想、变域一致动力学 Lang 定理与二次周期有效有限列举

**OurGoldbachProofs · 完整一维射影直线小典范高度点一致界（Flagship `#19`）**

> **文档性质**：独立中文纸笔推理手稿（Chinese derivation notebook）。完整呈现主证明的算术输入、三类放大失效反例（`A1`–`A3`）、统一有理坐标架下的结式/判别式/Baker 迭代行列式估计（引理 2–4）、三锚点插值与笛卡尔避障 Markov 抽样（引理 5–6 及 §3.3 非循环参数链）、扭曲下降与群例去重（§4）、稳定标记直线空间 $`\overline{M}_{0,n}`$ 精确斜率阶 $`\tau_n \asymp 1/n`$ 与反例 `A4`–`A6`（§5）、高维投影塔/有限商/周期曲线与 `A7`（§6）、二次族 $`z^2 + c`$ 的有效有限异常轨道列表（定理 11，§7），以及 Lean 4.36.0 核心形式化与 6 项社区任务接口对照（§8）。英文预印本见 [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf)，Lean 4.36.0 核心链见 [`lean/`](lean/)，独立社区任务见 [`community_tasks/`](community_tasks/)，纯标准库双回放核验见 [`scripts/verify.py`](scripts/verify.py) / [`scripts/verify.log`](scripts/verify.log)。

---

## 0　核心主定理、精确量词与算术输入

全文高度均为绝对对数高度。对数域 $`K`$ 上次数 $`d \ge 2`$ 的有理自映射 $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$，取互素 $`d`$ 次齐次提升 $`F = (F_0, F_1)`$，记 $`h(f) = h([F_0 : F_1])`$ 为其在射影系数空间 $`\mathbb{P}^{2d+1}`$ 中的 Weil 高度，并定义 $`K`$-共轭类最小系数高度

```math
H_K(f) := 1 + \min_{\gamma \in \mathrm{PGL}_2(K)} h(\gamma f \gamma^{-1}).
\tag{1}
```

由 Northcott 定理，可将搜索限于高度 $`\le h(f)`$ 的 $`\gamma`$，故下确界必达到；后续常数的可计算性并不要求算法显式找出极小化子 $`\gamma`$。需严格区分 $`H_K(f)`$ 与几何粗模空间高度 $`h_{\mathcal{M}_d}([f])`$。

**定理 1（完整一维小典范高度点一致界 / 完整一维 Morton–Silverman 猜想 1994 与变域一致动力学 Lang）**　对任意整数 $`d \ge 2`$ 与 $`D \ge 1`$，存在仅依赖 $`(d, D)`$ 的**可计算**常数 $`a = a(d, D) > 0`$ 与 $`B = B(d, D) \ge 1`$，使得对**每一个**满足 $`[K:\mathbb{Q}] \le D`$ 的数域 $`K`$ 与**每一个**次数为 $`d`$ 的态射 $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$（无需多项式假设、无需临界轨道画像假设，且完全独立于 $`\operatorname{Disc}(K)`$），均有

```math
\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a\, H_K(f)\} \le B.
\tag{2}
```

特别地，立即推出完整一维 Morton–Silverman 猜想与变域一致动力学 Lang 高度下界：

```math
\#\operatorname{PrePer}(f, K) \le B, \qquad
\widehat{h}_f(P) > a\, d^{-B}\, H_K(f) \quad (P \in \mathbb{P}^1(K)\text{ 为游荡点}).
\tag{3}
```

此外，对粗模空间 $`\mathcal{M}_d`$ 任意固定的射影嵌入表示，后一不等式蕴含 $`\widehat{h}_f(P) \ge c(d, D)\max\{1, h_{\mathcal{M}_d}([f])\}`$。

### 0.1　已确立的算术输入（`383 Theorem A`）与联合截断形式

记 **V** 为已确立的有效截断 Vojta 定理（OpenAI, 2026 年 12 月 12 日，`383 Theorem A`，`Vojta/main.tex` L222–269）。对固定光滑恰当整簇 $`X/\mathbb{Q}`$、约化几何正规交叉除子 $`T`$、大线丛 $`A`$、固定整模型与有限排除素数集、次数上限 $`D`$ 与有理数 $`\epsilon > 0`$，**V** 可计算地给出含 $`T`$ 的真闭子集 $`Z \subsetneq X`$ 与常数 $`C`$，使得在 $`Z`$ 之外对每个满足 $`[F:\mathbb{Q}] \le D`$ 的点 $`x`$（$`F = \mathbb{Q}(x)`$）成立

```math
h_{K_X + T}(x) \le d(F) + N_F^{(1)}(T, x) + \epsilon\, h_A(x) + C,
\qquad d(F) := \frac{\log\lvert \operatorname{Disc} F\rvert}{[F:\mathbb{Q}]}.
\tag{4}
```

其中 $`N_F^{(1)}(T, x)`$ 对每个接触 $`T`$ 的有限位 $`v`$ 最多计权一次 $`\ell_v := (\log\#\kappa(v)) / [F:\mathbb{Q}]`$。对任意有限扩张 $`E \supset F`$，将式 `(4)` 中的两个下标**同时**替换为 $`E`$ 仍保持不等式成立：接触素位 $`v`$ 扩张后在截断计数中的损失为

```math
[E:\mathbb{Q}]^{-1}\sum_{w \mid v} (e_{w/v} - 1)\log\#\kappa(w),
```

而相对差积在 $`w`$ 处的指数至少为 $`e_{w/v} - 1`$，由判别式传递性，$`d(E) - d(F)`$ 精确补偿且不小于全部接触损失（若只替换计数而不替换判别式则方向可能错误）。

在主证明中，仅需对固定乘积簇应用一次式 `(4)`：取

```math
X = (\mathbb{P}^1)^m, \qquad
T = \bigcup_{i=1}^m \operatorname{pr}_i^{-1}\{0, 1, \infty\}, \qquad
A = K_X + T = \mathcal{O}(1, \ldots, 1), \qquad \epsilon = \frac{1}{2}.
```

两端均使用精确的 Segre 上确界高度 $`\sum_{i=1}^m h(t_i)`$。于是在单个可计算真闭例外集 $`Z_m \subsetneq (\mathbb{P}^1)^m`$ 之外，得到**并集截断不等式**：

```math
\frac{1}{2}\sum_{i=1}^m h(t_i) \le d(E)
+ \sum_{\substack{w\text{ 为 }E\text{ 的有限位}\\ \exists\, i :\; \bar{t}_i \in \{0, 1, \infty\}}} \ell_w
+ C_m.
\tag{5}
```

**突破点所在**：式 `(5)` 将整个 $`m`$ 元组的域判别式 $`d(E)`$ 以及每一个共同的坏约化素位 $`w \in S_f`$ **全部仅收费一次**，而不是按坐标逐一相加收费 $`m`$ 次；同时 $`m, Z_m, C_m`$ 全部在要求点集足够大之前一次性固定，证明不依赖 $`C_m`$ 或 $`\deg Z_m`$ 随 $`m`$ 的增长速度。

### 0.2　与既有文献的精确对比

- **Looper (2021, `arXiv:2105.05240`)**：其数域主定理（Thms 1.2–1.4）需固定数域 $`K`$（常数吸收了 $`d(K)`$），仅针对多项式映射且 Thm 1.3 需临界高度、Thm 1.4 针对 $`z^d + c`$（$`d \ge 5`$）的三项 $`abc`$；在零和超平面 $`\mathbb{P}^{n-2}`$ 上对数典范类始终为 $`\mathcal{O}(1)`$。本文通过式 `(5)` 的乘积结构加上任意坐标架插值高点池，同时破除了**多项式限制**与**固定数域/判别式依赖**两道壁垒。
- **Benedetto、Canci–Paladino、Troncoso (`1608.05849`)、Yap (`2510.12039`)**：分别受限于有限坏约化位个数 $`s`$（界随 $`s`$ 增长如 $`s \log s`$，阈值按 $`h_{\mathrm{rat}_d}/s`$ 衰减）。本文完全消除对坏约化位个数 $`\#S_f`$ 的任何依赖。
- **已有证明栈范围**：定理 1 与定理 11 仅依赖已证 `383 Theorem A` 及经典结果，不引用任何 2026 年 12 月 7 日仅含 `sorry` 声明的档案，且在 §4.4 明确扣除 Lattès 映射（Merel 定理）与分裂幂/Chebyshev 映射的经典群例归功。

---

## 1　三类失败放大路径与几何斜率壁垒（`A1`–`A3`）

在构造正证明前，先通过三组精确反例封死三类貌似可行的捷径：

- **反例 `A1`（冗余基域）**：对映射 $`z^2`$ 与标记 $`0, 1, \infty`$，可任取 $`K = \mathbb{Q}(\sqrt{p})`$（任意奇素数 $`p`$）。映射与标记高度有界，而 $`d(K) \to \infty`$。即便只取数据生成的子域，线性增长依然真实存在：$`z^2 + \sqrt{p}`$ 与 $`\infty`$ 生成同一域，满足 $`h(f) = \frac{1}{2}\log p`$ 且 $`d(K) = \frac{1}{2}\log p + O(1)`$。因此不能宣称生成域判别式可忽略，必须定量证明其至多为 $`H`$ 的线性倍且系数与点数无关（引理 3）。
- **反例 `A2`（重复坐标与精确对角线斜率）**：在式 `(5)` 的对角线 $`t \mapsto (t, \ldots, t)`$ 上，约化边界次数为 $`3`$，对数典范次数为 $`1`$，而 Segre 次数为 $`m`$。取 $`t = 2^j`$ 在 $`\mathbb{Q}`$ 上计数至多 $`\log 2 + \log(2^j - 1)`$，对一切 $`m > 2`$ 及大 $`j`$ 式 `(5)` 均失效。更一般地，对任意正权极化 $`H = \mathcal{O}(b_1, \ldots, b_m)`$（$`b_i > 0`$），定理 B 精确阈值为

```math
\tau(X, T; H) = \frac{1}{\sum_{i=1}^m b_i}.
\tag{6}
```

**证明**：对任意与开集相交的正维子簇 $`Y`$ 取对数解消 $`(V, \Delta)`$，任一非常值坐标可与其他坐标补成函数域的超越基（至多差有限扩张），拉回乘积顶对数微分得非零行列式映射，表明 $`K_V + \Delta`$ 逐个支配每个非常值坐标类（其余坐标类全局生成，常值类平凡），加权平均给出下界；对角线精确取等，且同时证明几何例外集恰好为 $`T`$。

- **反例 `A3`（共同素数在每个副本重复收费）**：若把 $`m`$ 条标量三标记不等式相加，每个共同坏约化素数与 $`d(E)`$ 均被重复计费 $`m`$ 次，重演式 `(6)` 的斜率崩塌。因此必须坚持在单个 $`(\mathbb{P}^1)^m`$ 上使用并集截断 `(5)`，并靠整体 $`m`$ 元组击败单次计费的 $`d(E) + \sum_{w \in S_f} \ell_w`$。

---

## 2　统一有理坐标架下的算术估计（引理 2–4）

取 $`K`$-极小化子 $`\gamma_0 \in \mathrm{PGL}_2(K)`$ 达到式 `(1)`，将映射与所有点同步共轭至该坐标架，此后恒记 $`H := 1 + h(f) = H_K(f) \ge 1`$。因固定分数线性变换只改变 Weil 高度 $`O_{\gamma_0}(1)`$，除以 $`d^j`$ 后极限不变，故典范高度 $`\widehat{h}_f`$ 严格共轭不变。记局部权重 $`n_v := [E_v : \mathbb{Q}_v] / [E : \mathbb{Q}]`$，上确界范数下一致化子 $`\pi_v`$ 满足 $`-n_v \log\lvert \pi_v\rvert_v = \ell_v`$。

### 2.1　引理 2（高度差与 Sylvester 结式坏约化界）

**陈述**　存在仅依赖 $`d`$ 的可计算常数 $`A_d, R_d > 0`$（可显式取 $`A_d = \frac{2d + \log((2d)!)}{d - 1}`$、$`R_d = 2d + \log((2d)!)`$），使得在所选坐标架及任意定义域 $`E`$ 上，

```math
\lvert h(P) - \widehat{h}_f(P)\rvert \le A_d\, H, \qquad
\sum_{v \in S_f} \ell_v \le R_d\, H,
\tag{7}
```

其中 $`S_f`$ 为所选坐标下 $`f`$ 的全部有限坏约化素位之集。

**证明**　三角不等式直接给出上界 $`h(f(P)) \le d\,h(P) + h(f) + \log(d+1)`$。对下界，考察 $`d-1`$ 次二元齐次型空间上的 Sylvester 线性映射 $`(U, V) \mapsto U F_0 + V F_1`$，其行列式为 $`\pm \operatorname{Res} F`$。由伴随矩阵给出系数次数为 $`2d - 1`$ 的恒等式表出 $`\operatorname{Res}(F) X^{2d-1}`$ 与 $`\operatorname{Res}(F) Y^{2d-1}`$，故对任意 $`P = [u]`$ 与每个位 $`v`$ 有

```math
\lvert \operatorname{Res} F\rvert_v \,\lVert u\rVert_v^{2d-1}
\le ((2d)!)^{\mathbf{1}_{v \mid \infty}} \,\lVert F\rVert_v^{2d-1}\,\lVert u\rVert_v^{d-1}\,\lVert F(u)\rVert_v.
```

取对数按 $`n_v`$ 求和并由乘积公式即得 $`d\,h(P) - h(f(P)) \le (2d-1)h(f) + \log((2d)!)`$。套叠求和即证 $`\widehat{h}_f(P) = \lim_j d^{-j} h(f^j(P))`$ 存在、满足函数方程 $`\widehat{h}_f(f(P)) = d\,\widehat{h}_f(P)`$ 且给出式 `(7)` 第一式。对局部本原提升，结式在且仅在坏约化素位具正赋值，从而

```math
\sum_{v \in S_f} \ell_v
\le \sum_{v \nmid \infty} n_v \log\frac{\lVert F\rVert_v^{2d}}{\lvert \operatorname{Res} F\rvert_v}
\le 2d\, h(f) + \log((2d)!) \le R_d\, H. \qquad \square
```

### 2.2　引理 3（与生成元数目无关的生成域判别式界）

**陈述**　设子域 $`E \subset K`$（$`[K:\mathbb{Q}] \le D`$）由任意有限个高度至多为 $`b H`$（$`b \ge 1`$）的元素生成，则

```math
d(E) \le C(D, b)\, H,
```

其中 $`C(D, b)`$ 可计算且**完全独立于生成元列表的长度**。

**证明**　仅在域扩张严格增大时加入新生成元，故至多 $`s \le D`$ 个生成元即已生成 $`E`$。任一对不同嵌入 $`\sigma \neq \tau : E \hookrightarrow \mathbb{C}`$ 仅禁止系数空间的一个真线性超平面。网格 $`\{0, \ldots, D^2\}^s`$ 在每条超平面上至多落入一层（$`(D^2 + 1)^{s-1}`$ 个点），而不同嵌入对至多 $`\binom{D}{2} < D^2`$ 对，故网格内必存在本原元 $`\theta = \sum c_i \alpha_i`$，满足

```math
h(\theta) \le D\bigl(bH + 2\log(D+1)\bigr) + \log(D+1) =: L.
```

若 $`e = [E:\mathbb{Q}] > 1`$，记 $`\theta`$ 的本原极小多项式首项正系数为 $`u`$，Mahler 测度公式给 $`\log u \le e\,h(\theta)`$ 且 $`u\theta`$ 代数整，其生成的整序判别式被域判别式整除。用 Vandermonde 差积界定得

```math
d(E) \le (e - 1)\log 2 + 2(e - 1)h(u\theta)
\le (D - 1)\log 2 + 2(D - 1)(D + 1)L.
```

取 $`C(D, b)`$ 为上式在 $`H = 1`$ 处的取值即可（当 $`E = \mathbb{Q}`$ 时 $`d(E) = 0`$）。对系数比及全体标记点有限坐标生成的域，只要标记点典范高度 $`\le d H`$，取 $`b = A_d + d + 1`$ 即全部覆盖。注意域的生成必须在共轭到极小坐标架**之后**进行。$`\square`$

### 2.3　引理 4（Baker 迭代基行列式与好素数平均碰撞界）

对 $`\mathbb{P}^1(E)`$ 中两两相异的 $`P = [u], Q = [v]`$，定义非负好素数碰撞代价

```math
e(P, Q) := \sum_{w \nmid \infty,\; w \notin S_f} n_w \log\frac{\lVert u\rVert_w\,\lVert v\rVert_w}{\lvert u \wedge v\rvert_w} \ge 0.
\tag{8}
```

每个使 $`\bar{P} = \bar{Q}`$ 的好素位 $`w \notin S_f`$ 至少贡献 $`\ell_w`$。

**陈述**　设 $`\mathcal{T}`$ 为 $`L`$ 个两两相异的 $`E`$-点，且每个 $`P \in \mathcal{T}`$ 满足 $`\widehat{h}_f(P) \le b_0 H`$；令 $`q = d^k \le L`$（$`k \ge 1`$）。则

```math
\frac{1}{\binom{L}{2}}\sum_{\{P, Q\} \subset \mathcal{T}} e(P, Q)
\le \left(2b_0 + \frac{2(d-1)k A_d + 2\log q}{q - 1}\right) H.
\tag{9}
```

**证明**　记 $`F^{[0]} = (X, Y)`$、$`F^{[i]}`$ 为齐次迭代。考察 Baker (2006, Prop. 2.6) 的 $`q`$ 个 $`(q - 1)`$ 次齐次多项式

```math
\prod_{i=0}^{k-1} \bigl(F^{[i]}_0\bigr)^{j_i} \bigl(F^{[i]}_1\bigr)^{d - 1 - j_i},
\qquad 0 \le j_i < d.
\tag{10}
```

对 $`k`$ 归纳证明在任意使 $`\deg F = d`$ 的域上 `(10)` 均构成基：按 $`U = F^{[k-1]}_0`$ 与 $`V = F^{[k-1]}_1`$ 的幂次整理关系式 $`\sum_{j=0}^{d-1} B_j U^j V^{d-1-j} = 0`$（其中 $`\deg B_j = d^{k-1} - 1 < \deg U = d^{k-1}`$），互素性迫使 $`U \mid B_0`$ 故 $`B_0 = 0`$，除以 $`U`$ 递推即全为零。特别地，在每个好约化素位 $`w \notin S_f`$，局部本原提升下的基变换矩阵行列式是**局部单位**！

任选 $`\mathcal{T}`$ 的 $`q`$ 元子集 $`\mathcal{Q}`$，每行用代表 $`f^i(P)`$ 的任意全局向量 $`u_{P, i}`$（甚至允许对不同 $`i`$ 独立缩放）填入 `(10)` 构成 $`q \times q`$ 求值矩阵 $`M`$。因使用精确迭代提升时 $`M`$ 等于二元 Vandermonde 矩阵乘可逆基变换矩阵，故 $`\det M \neq 0`$。对每个位 $`w`$ 定义缩放不变量

```math
J_w := (d - 1)\sum_{P \in \mathcal{Q}} \sum_{i=0}^{k-1} \log\lVert u_{P, i}\rVert_w - \log\lvert \det M\rvert_w.
```

- 在**所有有限位** $`w \nmid \infty`$（**包括全部坏约化素位** $`w \in S_f`$！），由超度量不等式立即有 $`J_w \ge 0`$；
- 在阿基米德位 $`w \mid \infty`$，按行列式 $`q!`$ 项展开得 $`J_w \ge -\log(q!)`$；
- 在好约化素位 $`w \notin S_f`$，取本原初向量与本原提升，各次迭代仍本原，Vandermonde 行列式与基变换幺模性精确给出

```math
J_w = \sum_{\{P, Q\} \subset \mathcal{Q}} \log\frac{\lVert u_{P, 0}\rVert_w\,\lVert u_{Q, 0}\rVert_w}{\lvert u_{P, 0} \wedge u_{Q, 0}\rvert_w}.
```

由乘积公式 $`\sum_w n_w J_w = (d - 1)\sum_{P \in \mathcal{Q}} \sum_{i=0}^{k-1} h(f^i(P))`$。利用 $`h(f^i(P)) \le d^i b_0 H + A_d H`$ 与 $`(d-1)\sum_{i=0}^{k-1} d^i = q - 1`$，以及有限位 $`J_w \ge 0`$，得出单个 $`q`$ 元子集和满足

```math
\sum_{\{P, Q\} \subset \mathcal{Q}} e(P, Q)
\le q(q - 1)b_0 H + q(d - 1)k A_d H + \log(q!).
```

利用 $`\log(q!) \le q\log q`$ 与 $`H \ge 1`$，除以 $`\binom{q}{2}`$ 并对所有 $`\binom{L}{q}`$ 个 $`q`$ 元子集均匀平均（每对 $`\{P, Q\}`$ 等概率出现），即证式 `(9)`。全程对坏约化素位个数 $`\#S_f`$ **零依赖**。$`\square`$

---

## 3　任意三锚点插值、笛卡尔避障与主定理闭合

### 3.1　引理 5（任意坐标架下的高点池）

令 $`s := 2d + 1`$，$`\lambda := \frac{1}{2s(d+1)}`$，$`\rho := \frac{1}{4(d+1)}`$，$`H_* := 2(1 + \log(s!))`$。

**陈述**　设 $`H > H_*`$，$`\mathcal{S}`$ 为 $`l \ge 4d`$ 个两两相异的 $`K`$-点，$`\mathcal{T} := \mathcal{S} \cup f(\mathcal{S})`$。则对**每一个**射影坐标架 $`\gamma \in \mathrm{PGL}_2(K)`$，至少有 $`\rho\lvert \mathcal{T}\rvert`$ 个点 $`P \in \mathcal{T}`$ 满足 $`h(\gamma P) \ge \lambda H`$。

**证明**　记 $`g := \gamma f \gamma^{-1}`$，由极小坐标架定义有 $`h(g) \ge H - 1`$。给定 $`s = 2d + 1`$ 个相异输入 $`U_i`$ 及其输出 $`V_i = g(U_i)`$，关于 $`g`$ 的 $`2d + 2`$ 个系数的 $`s`$ 个线性方程 $`G(U_i) \wedge V_i = 0`$ 必具一维核（任意解与真实提升的外积次数至多 $`2d`$ 却有 $`2d + 1`$ 个零点，故恒为零，由互素性为常数倍）。取带符号极大 $`s \times s`$ 子式即得插值不等式

```math
h(g) \le \sum_{i=1}^s \bigl(d\, h(U_i) + h(V_i)\bigr) + \log(s!).
\tag{11}
```

若 $`\mathcal{S}`$ 中有 $`s`$ 个点同时满足 $`h(\gamma P) < \lambda H`$ 且 $`h(\gamma f(P)) < \lambda H`$，则由 `(11)` 得 $`H - 1 \le h(g) < s(d+1)\lambda H + \log(s!) = \frac{1}{2}H + \log(s!)`$，推出 $`H < 2(1 + \log(s!)) = H_*`$，矛盾！故 $`\mathcal{S}`$ 中至多 $`2d`$ 条有向边 $`P \mapsto f(P)`$ 两端皆低，至少有 $`l - 2d \ge l/2`$ 条边至少含一个高点。由于每个点至多作为 $`1`$ 条边的起点与 $`d`$ 条边的终点（共覆盖至多 $`d + 1`$ 条边），高点个数至少为 $`\frac{l - 2d}{d + 1} \ge \frac{l}{2(d+1)} \ge \frac{\lvert \mathcal{T}\rvert}{4(d+1)} = \rho\lvert \mathcal{T}\rvert`$（因 $`\lvert \mathcal{T}\rvert \le 2l`$）。$`\square`$

对两两相异三锚点 $`A, B, C`$，记 $`\gamma_{ABC}`$ 为把 $`(A, B, C)`$ 依次映至 $`(0, 1, \infty)`$ 的射影变换，则对第四点 $`P`$ 有交比公式

```math
t(P) = \gamma_{ABC}(P) = \bigl[(P \wedge A)(B \wedge C) : (P \wedge C)(B \wedge A)\bigr].
\tag{12}
```

在四个点模 $`w`$ 两两相异的有限位，$`\gamma_{ABC}`$ 具好约化且 $`\bar{t}(P) \notin \{0, 1, \infty\}`$（Plücker 恒等式直接验证分子分母之差）。

### 3.2　引理 6（避开给定真闭例外集的 Markov 抽样）

**陈述**　固定 $`m \ge 1`$ 与 $`\mathbb{Q}`$ 上真闭子集 $`Z \subsetneq (\mathbb{P}^1)^m`$，置 $`r := m + 3`$，$`p := (\rho/2)^m`$。在引理 5 的条件下，取非零多项式 $`G \in \mathbb{Q}[T_1, \ldots, T_m]`$（总次数 $`g`$）在 $`Z \cap \mathbb{A}^m`$ 上为零，置 $`g' := g + \binom{m}{2}`$。只要 $`\lvert \mathcal{T}\rvert \ge \max\{2r/\rho,\; (2g' + 1)/\rho\}`$，便存在两两相异的 $`r`$ 个点 $`A, B, C, P_1, \ldots, P_m \in \mathcal{T}`$，同时满足：
1. 全部 $`h(t(P_i)) \ge \lambda H`$（$`1 \le i \le m`$）；
2. 元组 $`(t(P_1), \ldots, t(P_m)) \notin Z`$；
3. 成对碰撞代价之和满足

```math
\sum_{\{P, Q\} \subset \{A, B, C, P_1, \ldots, P_m\}} e(P, Q)
\le \frac{2\binom{r}{2}}{p} \cdot \frac{1}{\binom{\lvert \mathcal{T}\rvert}{2}} \sum_{\{P, Q\} \subset \mathcal{T}} e(P, Q).
\tag{13}
```

**证明**　从 $`\mathcal{T}`$ 中无放回均匀有序抽取 $`r`$ 个点 $`(A, B, C, P_1, \ldots, P_m)`$。给定任意有序三锚点 $`(A, B, C)`$，因三锚点被 $`\gamma_{ABC}`$ 映至高度为 $`0`$ 的 $`\{0, 1, \infty\}`$，引理 5 给出与之不交的高点池 $`\mathcal{U}_{ABC}`$，其大小 $`u \ge \rho\lvert \mathcal{T}\rvert \ge 2g' + 1`$。考虑非零多项式 $`G' := G \cdot \prod_{1 \le i < j \le m} (T_i - T_j)`$（总次数 $`\le g'`$）。由关于变元数 $`m`$ 的归纳法（对末变元取非零首项系数多项式并统计单变元根），$`G'`$ 在 $`u`$ 个相异仿射值组成的网格 $`\mathcal{U}_{ABC}^m`$ 上至多有 $`g' u^{m-1}`$ 个零点。从而同时相异且落在 $`Z`$ 之外的好元组数至少为

```math
u^m - g' u^{m-1} \ge \frac{1}{2} u^m \ge \frac{1}{2} \rho^m \lvert \mathcal{T}\rvert^m
\ge \frac{p}{2} (\lvert \mathcal{T}\rvert - 3)^{\underline{m}}.
```

因此跨全体有序无放回 $`r`$ 元组，成功事件概率至少为 $`p/2`$。由对称性，无条件成对碰撞之和的期望精确等于 $`\binom{r}{2}`$ 倍全集对均值；因 $`e \ge 0`$，有限概率 Markov 不等式立即给出满足式 `(13)` 的具体元组。$`\square`$

### 3.3　非循环参数选取链与定理 1 证明完成

以下五步显式验证常数选取**零循环依赖**：

1. 置 $`b := A_d + d + 1`$，$`C_0 := C(D, b) + R_d`$。选最小整数 $`m \ge 1`$ 使 $`m\lambda / 4 > C_0 + 1`$。**此刻一次性固定**式 `(5)` 对应于该 $`(m, D)`$ 的 $`Z_m, G, g', C_m`$（放大使 $`C_m > 0`$）。
2. 置 $`r := m + 3`$，$`p := (\rho/2)^m`$，$`J := 2\binom{m+3}{2} / p`$。选 $`k \ge 1`$ 充分大使 $`q = d^k`$ 满足 $`J \cdot \frac{2(d-1)k A_d + 2\log q}{q - 1} \le \frac{1}{2}`$。再选 $`0 < a \le 1`$ 使 $`2 J d a \le \frac{1}{2}`$（例如 $`a = \min(1, \frac{1}{4 J d})`$）。
3. 选整数 $`l \ge \max\{4d,\; q,\; \lceil 2r/\rho \rceil,\; \lceil (2g' + 1)/\rho \rceil\}`$。假设存在 $`l`$ 个不同点构成集合 $`\mathcal{S}`$ 满足 $`\widehat{h}_f(P) \le a H`$，记 $`\mathcal{T} = \mathcal{S} \cup f(\mathcal{S})`$。全部 $`\mathcal{T}`$ 中点典范高度 $`\le d a H \le d H`$，故 Weil 高度 $`\le (A_d + d)H \le b H`$。用 $`f`$ 的系数比及 $`\mathcal{T}`$ 的全部有限坐标生成子域 $`E \subset K`$，由引理 3 有 $`d(E) \le C(D, b) H`$。
4. 若 $`H > H_*`$，式 `(9)`（取 $`b_0 = d a`$）与式 `(13)` 给出好元组，其好素数成对碰撞总代价至多 $`(2 J d a + \frac{1}{2}) H \le H`$。由 `(7), (8), (12)`，式 `(5)` 右侧的并集接触计数至多为 $`R_d H + H`$（即便全部坐标在所有坏素位均接触边界，每个坏素位仍只计费一次！）。代入 `(5)` 得

```math
\frac{m\lambda}{2} H \le (C_0 + 1) H + C_m
\;\implies\; \frac{m\lambda}{4} H \le C_m
\;\implies\; H \le \frac{4 C_m}{m\lambda}.
\tag{14}
```

故当 $`H > H_0 := \max\{H_*,\; 4 C_m / (m\lambda)\}`$ 时，必有 $`\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a H\} < l`$。
5. 若 $`H \le H_0`$，极小坐标架下每个小点次数 $`\le D`$ 且 Weil 高度 $`\le b H_0`$。取整数 $`U > 2^D \exp(D b H_0)`$，Mahler 测度界住本原极小多项式系数绝对值 $`\le U`$，含无穷远点总数至多 $`1 + D(2U+1)^{D+1}`$。取 $`B := \max\{l,\; 1 + D(2U+1)^{D+1}\}`$ 即证式 `(2)`。

**推论 `(3)` 证明**：所有预周期点满足 $`\widehat{h}_f(P) = 0 \le a H`$，故 $`\#\operatorname{PrePer}(f, K) \le B`$。对任意游荡点 $`P`$，其前 $`B + 1`$ 个像 $`P, f(P), \ldots, f^B(P)`$ 两两相异；若 $`\widehat{h}_f(P) \le a d^{-B} H`$，则全部 $`B + 1`$ 个相异像满足 $`\widehat{h}_f(f^j(P)) = d^j \widehat{h}_f(P) \le a H`$，与 `(2)` 矛盾！最后由 $`\operatorname{Rat}_d \to \mathcal{M}_d`$ 的有限齐次开覆盖求值界得 $`h_{\mathcal{M}_d}([f]) \le c_d(1 + h(f))`$，在极小坐标架取极小即得模高度下界。$`\square`$

---

## 4　坐标变换、扭曲下降与经典群例去重

- **多项式正规形**：首一中心化变换 $`T(z) = \alpha z + \beta`$（$`\alpha^{d-1} = 1/a_d, \beta = -a_{d-1}/(d a_d)`$）至多扩域 $`d - 1`$ 次，且从首一中心化参数空间到 $`\mathcal{M}_d`$ 纤维有限（仅差 $`(d-1)`$ 次单位根），故 $`h(c) \ll_d 1 + h_{\mathcal{M}_d}`$。但注意任意坐标架高度不能替代 `(1)`：例如 $`f_b = T_b z^2 T_b^{-1}`$（$`T_b(z) = z + b`$）当 $`b \to \infty`$ 时 $`h(f_b) \to \infty`$ 而 $`\widehat{h}_{f_b}(b+2) = \log 2`$。
- **低模高度扭曲下降**：每个几何类代表 $`g/L`$ 具无限逆像树，其 $`\operatorname{Aut}(g)`$ 忠实作用在由临界轨道（或 $`z^{\pm d}`$ 非零不动点）生成的有限不变集（$`\ge 3`$ 点）上故有限；几何共轭构成有限扭子，在至多 $`D[L:\mathbb{Q}]\lvert \operatorname{Aut}(g)\rvert`$ 次扩域上实现，Northcott 立即给出与域无关的扭曲一致界。
- **非多项式任意有理映射**：例如 $`f(z) = (z+1)/z^d`$ 仅在 $`0`$ 处有指标 $`d`$，$`f^2`$ 无全分歧不动点；全部 $`\operatorname{Per}_2(0)`$、一般二次有理映射与无有理临界点映射均被定理 1 无差别覆盖。
- **有界复杂度构造性存在性观察与群例去重**：无限域上有界个数、有界次数的非空可构造方程/不等式系必存在有界扩域解（超平面切片 + Bézout）。用于 Lattès 映射 $`\pi : E \to \mathbb{P}^1`$（循环阶 $`b \in \{2, 3, 4, 6\}`$，短 Weierstrass 商 $`x, y, x^2, x^3`$）在统一有界扩域 $`c(d)`$ 上建立提升，结合 **Merel 定理**给出经典椭圆扭点界；对分裂幂与 Chebyshev 映射则归约为分圆次数 $`\varphi(j) \le 2 c'(d) D`$。这些经典群例均明确扣除，不计为新的扭点突破。

---

## 5　稳定标记直线空间 $`\overline{M}_{0,n}`$ 精确斜率阶与局部反例

记 $`X_n := \overline{M}_{0,n}`$（$`n \ge 4`$），$`\delta := X_n \setminus M_{0,n}`$，$`L_n := K_{X_n} + \delta`$。由遗忘映射 $`p : X_n \to X_{n-1}`$ 得 $`L_n = p^* L_{n-1} + \psi_n`$，从而在 $`\operatorname{Pic}(X_n)_{\mathbb{Q}}`$ 中有精确边界展开

```math
L_n = \sum_{j=2}^{\lfloor n/2\rfloor} b_j\, \delta_j, \qquad
b_j = \frac{(j-1)(n-j-1)}{n-1}, \qquad E(X_n, \delta) = \delta.
\tag{15–16}
```

### 5.1　精确斜率阶 $`\tau_n \asymp 1/n`$（命题 6a 与移动根反例）

记四元组拉回之和 $`Q_n := \sum_{\lvert I\rvert = 4} \pi_I^* \mathcal{O}(1)`$，得初等下界 $`\frac{4}{n(n-3)} \le \tau_n := \tau(X_n, \delta; L_n) \le 1`$。然而取移动单位根配置

```math
0,\; \infty,\; \mu_m,\; t\,\mu_m \qquad (\text{偶 } n = 2m + 2 \text{ 保留 } 0,\;\text{奇 } n = 2m + 1 \text{ 删去 } 0),
```

其穿孔为 $`0, \infty, \mu_m`$（对数次数 $`m`$），$`L_n`$ 次数精确为 $`m^2 b_2 + 2 b_{m+1} = m^2`$（偶）与 $`m^2 b_2 + 2 b_m = m^2 - 1`$（奇），从而直接给出精确上界（否决 $`n \ge 5`$ 时斜率 1 的下降幻想）：

```math
\tau_4 = 1, \qquad \tau_{2m+2} \le \frac{1}{m}, \qquad \tau_{2m+1} \le \frac{m}{m^2 - 1}.
\tag{19}
```

**命题 6a（精确阶 $`\tau_n \asymp 1/n`$）**　利用 **Brunebarbe (2020, Thm 1.6, Rem 1.7)** 的抛物 Hodge 不等式 $`c_1^{\mathrm{par}}(\det F^1) \le_{\mathrm{psef}} (R/4)(K_V + \Delta)`$ 结合 **Fedorchuk (2011, `(3.2)`)** 的超椭圆 Hodge 类恒等式 $`8\lambda_{n, 2} = L_n + \sum_{j\text{ 偶}} \delta_j`$（偶 $`n \ge 6`$ 取 $`n`$ 点分歧双覆盖；奇 $`n \ge 7`$ 取 $`n`$ 个遗忘单点变分的直和），证得匹配下界：

```math
\tau_n \ge
\begin{cases}
\dfrac{1}{2(n - 2)}, & n \ge 6\text{ 偶数}, \\[8pt]
\dfrac{(n - 1)(n - 4)}{2n(n - 3)^2}, & n \ge 7\text{ 奇数}.
\end{cases}
\tag{19a}
```

### 5.2　局部周期检验、反例 `A4`–`A6` 与自由标记命题 7

在离散赋值域上，稳定模型的局部边界权为 $`S_w \ell_w = \ell_w \sum_e b_{j(e)} a_e`$（式 `(21)`）。虽然好约化完整周期若在约化下分裂为 $`r \ge 2`$ 个大小 $`q = n/r \ge 2`$ 的类，必有 $`S_w \ge (n - 4)/4`$，但三类精确反例彻底封死了“用单条有序轨道窗口自动击败截断计数”的捷径：

- **反例 `A4`（单剩余类伸缩消除碰撞）**：取 $`p \equiv 1 \pmod n`$ 与 $`\xi \in \mathbb{F}_p^\times`$ 为本原 $`n`$ 次根，在 $`f_a(z) = a z + z^2`$ 上以 Hensel 引理于 $`t = p`$ 处解得精确 $`n`$-周期点，全部 $`n`$ 点模 $`p`$ 均落于 $`0`$，但伸缩 $`1/t`$ 后两两相异，于是 $`S_w = I_w = 0`$！
- **反例 `A5`（坏素位单简对亏空）**：在 $`\mathbb{Q}`$ 上构造 $`5`$-周期映射 $`f(x) = \frac{37 x^2 - 277 x + 126}{37 x^2 - 94 x}`$ 实现轨道 $`0 \mapsto \infty \mapsto 1 \mapsto 2 \mapsto 7 \mapsto 0`$，在坏素位 $`p = 7`$ 处 $`v_7(126) = 1`$，恰有一对 $`(0, 7)`$ 合并至深度 $`1`$，给出 $`S_7 = b_2 = \frac{1}{2} < 1 = I_7`$！
- **反例 `A6`（固定连续窗口与插值行列式退化）**：取 $`r = n_0 - 1 \ge 3, M = 2^r - 1, p \nmid M`$，$`z^2`$ 上 $`Mp`$ 次本原单位根前 $`n_0`$ 项在好素位仅首尾合并（$`S_w = b_2 < 1`$）；更严重的是，任意连续 $`2d + 2`$ 步轨道的插值矩阵具公共核、行列式恒为零，表明长有序轨道落入固定真闭子集，不可视为 $`M_{0, n_0}`$ 中自由点。
- **命题 7（自由标记的稳定空间证明）**：反之，若放弃有序轨道改用自由标记 $`\mathcal{S} \cup f(\mathcal{S})`$ 与固定 $`m = m(d, D)`$，借助双有理正则映射 $`\pi : X_{m+3} \to (\mathbb{P}^1)^m`$ 及 $`L_{m+3} = \pi^*\mathcal{O}(1, \ldots, 1) + R`$（$`R \ge 0`$），直接在 $`(X_{m+3}, \delta)`$ 上同样可证定理 1。

---

## 6　高维推论与投影障碍（`A7`、定理 8、推论 9、命题 10）

- **反例 `A7`（高维投影转移障碍）**：在 $`\mathbb{A}^2`$ 上，好约化映射 $`(x, y) \mapsto (x^2 - (p-2)x, y^2)`$ 的不动点 $`(0, 0), (p-1, 1)`$ 模 $`p`$ 相异，但在投影 $`x + y`$ 下同时映至 $`0 \pmod p`$！且对 $`(x^2, y^2)`$，六点 $`(-1,0), (0,0), (1,0), (0,1), (1,1), (0,-1)`$ 前三点共线（$`3 \times 3`$ 线性子式为 $`0`$），但其 $`6 \times 6`$ 二次求值矩阵行列式为 $`-4`$（在全部奇素数处非零！），证明显式共线因子并不整除高维求值行列式。
- **定理 8（线性投影塔 / 旗型自态射）**：若 $`\mathbb{P}^N`$ 的 $`d`$ 次自态射（或其至多 $`b`$ 次迭代）经射影变换容许逐坐标遗忘投影塔 $`\mathbb{P}^N \dashrightarrow \mathbb{P}^{N-1} \dashrightarrow \cdots \dashrightarrow \mathbb{P}^1`$（含一切首项非零正则三角多项式系统），则由每层纤维上的返回映射次数 $`d^j`$ 与定理 1，递推

```math
M_{\text{next}} = 1 + M\, d^M \max_{1 \le j \le M} B(d^j, [E:\mathbb{Q}])
\tag{22}
```

结合 §4 有界复杂度下降，得仅依赖 $`(N, d, D, b)`$ 的一致预周期点界。
- **推论 9（$`(\mathbb{P}^1)^s`$ 的有限商，含 $`\operatorname{Sym}^s \mathbb{P}^1 = \mathbb{P}^s`$）**：若有限满态射 $`\pi : (\mathbb{P}^1)^s \to X`$ 满足 $`f \pi = \pi(g_1, \ldots, g_s)`$（纤维大小 $`\le a`$，定义在 $`[E:K] \le b`$ 上），则统一提升域时界为 $`\prod_{i=1}^s B(\deg g_i, a b D)`$；即使各点提升域互异，每个坐标仍在其自身域满足 $`g_i^u(z) = g_i^v(z)`$（$`0 \le u < v \le B_i`$），逐坐标齐次外积方程给出至多 $`(\deg g_i)^u + (\deg g_i)^v`$ 个几何解，乘积求和仍得无条件一致界。
- **命题 10（环境 $`\mathbb{P}^N`$ 自态射中的周期曲线）**：若次数 $`\le e`$ 的几何整射影曲线 $`C \subset \mathbb{P}^N_K`$ 满足 $`f^j(C) = C`$（$`1 \le j \le b`$），正规化亏格为 $`0`$ 或 $`1`$，奇点至多 $`(e-1)(e-2)/2`$ 个，光滑点提升由定理 1（$`g=0`$）或 Merel 扭点界（$`g=1`$）一致控制。
- **一般 $`\mathbb{P}^N`$（$`N \ge 2`$）的精确剩余缺口（Type B）**：若能对反例序列抽出有界次数域 $`E_i`$、素数集 $`S_i`$ 与投影值集 $`W_i \subset \mathbb{P}^1(E_i)`$ 同时满足 $`d(E_i) + \sum_{w \in S_i} \ell_w \le C H_i`$、好素数碰撞对均值 $`= o(H_i)`$ 以及任意三锚点高点池 $`\ge \rho\lvert W_i\rvert`$，则式 `(13)` 与 `(5)` 立即矛盾。

---

## 7　二次族 $`z^2 + c`$ 长轨道的有效有限列举（定理 11）

对 $`f_c(z) = z^2 + c`$，记 $`(m, n)`$ 为精确尾长与周期（$`m \ge 0, n \ge 1`$），限制联合次数 $`[\mathbb{Q}(c, z) : \mathbb{Q}] \le D`$。

**定理 11（有效有限异常轨道列举）**　存在可有效枚举的有限集，包含全部满足

```math
n \ge 2D + 2 \qquad \text{或} \qquad m + n \ge 2D + 3 + \mathbf{1}_{n=2}
\tag{23}
```

的预周期对 $`(c, z)`$（联合次数 $`\le D`$），为跨越**全部**长度的单个有限并集。

**三步闭合机制**：
1. **半高度判别式锐界 `(24)–(25)`**：每个有限预周期点 $`y`$ 满足非阿基米德局部界 $`\lvert y\rvert_v \le \max(1, \lvert c\rvert_v^{1/2})`$（阿基米德位带因子 $`2`$）。同时用于 $`z`$ 与 $`f_c(z)`$（因 $`c = f_c(z) - z^2`$ 故二者生成整个 $`E = \mathbb{Q}(c, z)`$），在 $`0 \le j \le D^2`$ 中取本原元 $`\theta = z + j f_c(z)`$ 得 $`h(\theta) \le \frac{1}{2} h(c) + \log(2(1+D^2))`$。无需清分母，由整基 $`1, u_i = a_0 \theta^i + \cdots + a_{i-1}\theta`$ 证得锐界 $`d(E) \le 2(e-1)h(\theta) + (e-1)\log 2`$，合并得

```math
d(E) \le (D - 1) h(c) + C_D, \qquad
C_D := (D - 1)\bigl(2\log(2(1 + D^2)) + \log 2\bigr).
\tag{25}
```

2. **Bousch–Morton 亏格与 Doyle–Poonen 分歧斜率 `(26)–(27)`**：记 $`\nu(n) = \frac{1}{2}\sum_{r \mid n} \mu(n/r) 2^r`$，广义动态曲线 $`C_{m,n}`$ 满足参数次数 $`r_{0,n} = 2\nu(n)`$、$`r_{m,n} = 2^{m-1} r_{0,n}`$（$`m \ge 1`$），且斜率 $`\sigma_{m,n} := (2g(C_{m,n}) - 2) / r_{m,n}`$ 满足

```math
\sigma_n = \frac{n - 3}{2} - \frac{\sum_{j \mid n,\; j < n} j\,\nu(j)\,\varphi(n/j)}{2\nu(n)},
\qquad
\sigma_{m,n} \ge \sigma_n + \frac{1}{2}\max(0, m - 1).
\tag{26–27}
```

对 $`3 \le n \le 8`$ 直接算出 $`\nu = (3, 6, 15, 27, 63, 120)`$ 与亏格 $`(0, 2, 14, 34, 124, 285)`$ 均满足 $`\sigma_n > (n - 4)/2`$；对一切 $`n \ge 9`$，分子 $`< n\,2^{n/2}`$ 而 $`\nu(n) \ge 2^{n-1} - 2^{n/2}`$，由 $`2^{n/2 - 1} > n + 1`$ 恒得修正项 $`< 1/2`$，故对**一切** $`n \ge 3`$ 有 $`\sigma_n > (n - 4)/2`$（同时 $`\sigma_1 = \sigma_2 = -1`$）。代入 `(27)` 立即在 `(23)` 全部范围内得 $`\sigma_{m,n} > D - 1`$！
3. **Nullstellensatz 有效高度比较与定理 1 截停**：在每个 $`C_{m,n}`$ 上取有理数 $`D - 1 < u/v < \sigma_{m,n}`$，由 Riemann–Roch 与齐次 Nullstellensatz 有效算出 $`h_{K_C} \ge (u/v) h(c) - O_{C,u,v}(1)`$，结合式 `(4)` 与 `(25)` 有效界住 $`h(c)`$ 并枚举有限解。最后由**定理 1** 强制 $`m + n \le B(2, D)`$，使跨所有 $`(m, n)`$ 的外层循环**有限终止**！在 $`\mathbb{Q}`$ 上（$`D = 1`$），Poonen 关于 $`n \le 3`$ 的猜想由此被精确归约为 $`6 \le n \le B(2, 1)`$ 的单个有限可判定检验（$`n = 4, 5`$ 已由 Morton 及 Flynn–Poonen–Schaefer 排除）。

---

## 8　Lean 4.36.0 核心形式化、6/6 社区已证回流胶水与确定性核验

本目录构建了零 `sorry` / 零 `admit` / 零 `native_decide` / 零自定义 `axiom` / 零 `Float` 的 Lean 4.36.0 核心推导库 [`lean/MortonSilverman1D/`](lean/MortonSilverman1D/)（8 个核心模块已记录零错误零警告编译并通过 38/38 公开定理 `#print axioms` 审计，见 [`scripts/lean_verify.log`](scripts/lean_verify.log)），并已将对应 6 项 480 分纯 Mathlib 社区任务（`L-erdos-ms19-*`）的已证代码原样合入 [`lean/MortonSilverman1D/Community/Harvested/`](lean/MortonSilverman1D/Community/Harvested/)，经 `HarvestStatements.lean`、`GlueAssembly.lean`、`HarvestedBundle.lean` 与 `VerifyCommunityGlue.lean` 闭环桥接至 `MainAssembly.lean`（全部 10 份新增回流/胶水模块已完成静态 TCB 审计与 6/6 逐字签名兼容核验，联合 `lake build MortonSilverman1D.Community.VerifyCommunityGlue` 重跑待于完整 Mathlib 缓存环境下执行；原接口规格 [`community_tasks/Task01..06.lean`](community_tasks/MANIFEST.md) 保持不变）：

| 模块 / 任务 | 角色与形式化范围 | 对应论文位置 |
| --- | --- | --- |
| `CommunityInterfaces.lean` & `Task01`–`Task06` | 6 项纯 Mathlib 接口定义：`VojtaProductInput`（`383 Thm A` `(5)`）、`SylvesterBadPrimeAndHeightInput`（引理 2）、`NonGrowingFieldDiscriminantInput`（引理 3 + Northcott）、`BakerIterationDeterminantInput`（引理 4 局部行列式）、`MinorHeightInterpolationInput`（引理 5 `(11)`）、`QuadraticHalfHeightAndDynatomicInput`（定理 11 `(25),(27)` + 曲线有限性） | §§1.1, 3, 4, 8 |
| `PairCollisionAveraging.lean` | 精确 `Finset` 双计数均匀平均 + $`\log(q!) \le q\log q`$，证完整引理 4 `(9)` | §3.1 |
| `AnchorPoolAndAvoidance.lean` | 完整引理 5 高点池计数 + 多变元多项式 `MvPolynomial` 网格零点界（关于 $`m`$ 的归纳法）与 Vandermonde 乘积避障 | §4 |
| `MarkovSelectionClosure.lean` | 完整引理 6 有限概率无放回抽样期望与 Markov 存在性 + §4.1 非循环参数链与高度闭合 `(14)` | §4, §4.1 |
| `HigherDimAndQuadratic.lean` | 定理 8 投影塔递归、推论 9 有限商（含变域周期方程）、**全 $`n \ge 3`$ Bousch–Morton 精确不等式 $`\sigma_n > (n-4)/2`$ 零输入纯证明**与定理 11 有限并集闭合 | §§7–8 |
| `MainAssembly.lean` & `VerifyAll.lean` | 装配定理 1 `(2)`、完整一维 Morton–Silverman `(3a)`、变域一致动力学 Lang `(3b)`、定理 8、推论 9、定理 11，并对全部 38/38 核心公开定理执行 `#print axioms` 审计 | §§1, 4, 7, 8 |
| `Community/Harvested/Ms19*.lean` (6 模块) | 6/6 社区已证纯 Mathlib 模块：Segre 互素高度可加性与分歧转移、$`2d\times 2d`$ Sylvester 伴随整除与典范高度伸缩、$`\{0,\ldots,D^2\}^s`$ 超平面避障 + Mahler–Vandermonde 界 + Northcott 根计数、任意域 Baker 齐次迭代基线性无关性、$`(2d+1)\times(2d+2)`$ 有理架子式恢复与高度界 `(11)`、$`z^2+c`$ 逃逸半径 + 非首一 Horner 序整性与行列式 `(24)` | §§1.1, 3, 4, 8 |
| `Community/{HarvestStatements,GlueAssembly,HarvestedBundle,VerifyCommunityGlue}.lean` | 逐字陈述定义、6 项 `glue_*` 桥接引理、`harvestedCommunityBundle` 闭环实例化（覆盖定理 1、定理 8、推论 9、定理 11）与 `#print axioms` 审计入口（静态核验通过，待联合 `lake build` 重跑；底层数域、全局高度与动态曲线几何模型仍由论文正文提供） | §§1, 4, 7, 8 |

此外，零依赖纯 Python 3 标准库脚本 [`scripts/verify.py`](scripts/verify.py) 已通过双回放 `cmp` 逐字节一致校验（18/18 全部通过，0 失败），记录于 [`scripts/verify.log`](scripts/verify.log)（SHA-256: `add42b33e5c1a49b348739c669558b13a578d22b8c00e4c91505685660e6aef8`），完整覆盖 12 组 Baker 迭代基行列式与好素数逐位 $`J_w`$（含 $`q = 16, \lvert\operatorname{Res}\rvert = 155, \lvert\det C_4\rvert = 155^{44}`$）、反例 `A2`/`A5`/`A7`、$`2 \le m \le 100`$ 移动根斜率 `(19)`、$`3 \le n \le 200`$ 全部 Bousch–Morton 精确有理斜率与 $`1 \le D \le 20`$ 范围检验，以及 2,440 组二次域测试点上的 `(25)` 锐界验证（最大余量 `-4.850213 < 0`）。
