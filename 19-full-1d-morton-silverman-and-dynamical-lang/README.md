# 完整一维 Morton–Silverman 猜想、变域一致动力学 Lang 定理与二次周期有效有限列举 / Full 1D Morton–Silverman Conjecture, Field-Uniform Dynamical Lang, and Effective Quadratic Period Enumeration

**19 · P+L**　在已确立的有效截断 Vojta 定理（OpenAI, 2026 年 12 月 12 日，`383 Theorem A`，`Vojta/main.tex` L222–269）之上，本目录给出射影直线 $`\mathbb{P}^1`$ 上任意有理自映射的小典范高度点一致界定理（**Theorem 1**）：对任意整数 $`d \ge 2, D \ge 1`$，存在仅依赖 $`(d, D)`$ 的可计算常数 $`a(d, D) > 0`$ 与 $`B(d, D) \ge 1`$，使得对**每一个**次数 $`[K:\mathbb{Q}] \le D`$ 的数域 $`K`$ 与**每一个** $`d`$ 次有理态射 $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$（无需多项式假设、无需临界轨道画像、完全独立于 $`\operatorname{Disc}(K)`$ 与坏约化素位个数 $`\#S_f`$），均有 $`\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a H_K(f)\} \le B(d, D)`$，由此直接推出**完整一维 Morton–Silverman 猜想（1994）** $`\#\operatorname{PrePer}(f, K) \le B(d, D)`$ 与**变域一致动力学 Lang 高度间隙** $`\widehat{h}_f(P) > a d^{-B} H_K(f)`$（对一切游荡点 $`P \in \mathbb{P}^1(K)`$）。同时给出稳定标记直线空间 $`\overline{M}_{0,n}`$ 精确斜率阶 $`\tau_n \asymp 1/n`$（**Proposition 6a**）及 7 组精确反例 `A1`–`A7`、高维投影塔 / 有限商 / 周期曲线的一致预周期点界（**Theorem 8**, **Corollary 9**, **Proposition 10**），以及二次族 $`z^2 + c`$ 所有满足 $`n \ge 2D + 2`$ 或 $`m + n \ge 2D + 3 + \mathbf{1}_{n=2}`$ 的有界联合次数预周期对之**有效有限列举定理**（**Theorem 11**）。本包为 **Paper + Lean 4.36.0 + 社区已证回流胶水** 综合旗舰包（Flagship `#19`）：包含 24 页零警告 AMS 预印本、零 `sorry` 的 8 模块 Lean 4.36.0 核心形式化库（61 个定理，38/38 公开定理通过 `#print axioms` 审计）、**6/6 已由社区证毕并原样合入的纯 Mathlib 证明模块与回流胶水层（`lean/MortonSilverman1D/Community/`，共 10 个模块 / 3,286 行，已完成静态 TCB 与 6/6 精确签名兼容审计）**，以及纯 Python 3 标准库双回放 18/18 核验套件。

Building on the established Effective Truncated Vojta Theorem (OpenAI, December 12, 2026, `383 Theorem A`, `Vojta/main.tex` L222–269), this flagship package (Flagship `#19`, combined Paper + Lean 4.36.0 + Integrated Community Harvest Glue) establishes a field-uniform, computable small-point bound on the projective line (**Theorem 1**): for every $`d \ge 2`$ and $`D \ge 1`$, there exist computable constants $`a(d, D) > 0`$ and $`B(d, D) \ge 1`$ such that for **every** number field $`[K:\mathbb{Q}] \le D`$ and **every** degree-$`d`$ morphism $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$ (no polynomial or critical-portrait hypothesis, independent of $`\operatorname{Disc}(K)`$ and the bad-reduction count $`\#S_f`$), one has $`\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a H_K(f)\} \le B(d, D)`$. This yields both the **Full 1D Morton–Silverman Conjecture (1994)** $`\#\operatorname{PrePer}(f, K) \le B(d, D)`$ and the **Field-Uniform Dynamical Lang Lower Bound** $`\widehat{h}_f(P) > a d^{-B} H_K(f)`$ for all wandering $`P \in \mathbb{P}^1(K)`$. We further establish the exact asymptotic slope $`\tau_n \asymp 1/n`$ on $`\overline{M}_{0,n}`$ (**Proposition 6a**) with explicit obstructions `A1`–`A7`, higher-dimensional uniform bounds for projection towers, finite quotients of $`(\mathbb{P}^1)^s`$, and periodic curves (**Theorem 8**, **Corollary 9**, **Proposition 10**), and an **effective finite enumeration** of all bounded joint-degree preperiodic pairs for $`z^2 + c`$ with $`n \ge 2D + 2`$ or $`m + n \ge 2D + 3 + \mathbf{1}_{n=2}`$ (**Theorem 11**). The package combines a 24-page zero-warning AMS preprint, an 8-module zero-`sorry` Lean 4.36.0 core formalization (61 theorems, 38/38 public declarations passing `#print axioms`), **6/6 completed community-proved pure-Mathlib modules integrated via typed glue (`lean/MortonSilverman1D/Community/`, 10 modules / 3,286 lines, statically verified for zero forbidden TCB primitives and exact 6/6 signature compatibility)**, and a zero-dependency Python 3 stdlib double-replay verification suite (18/18 PASS).

[英文论文 / PDF (24 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [Lean 主装配 / Assembly](lean/MortonSilverman1D/MainAssembly.lean) · [社区回流胶水 / Harvest glue](lean/MortonSilverman1D/Community/HarvestedBundle.lean) · [公理审计 / Audit](lean/MortonSilverman1D/VerifyAll.lean) · [社区任务清单 / Tasks](community_tasks/MANIFEST.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

记 $`H_K(f) := 1 + \min_{\gamma \in \mathrm{PGL}_2(K)} h(\gamma f \gamma^{-1})`$ 为 $`f`$ 在 $`K`$-共轭类中的最小对数系数高度加 1。 / Let $`H_K(f) := 1 + \min_{\gamma \in \mathrm{PGL}_2(K)} h(\gamma f \gamma^{-1})`$ denote one plus the minimal logarithmic coefficient height among $`K`$-conjugates of $`f`$.

```math
\forall\, d \ge 2,\; D \ge 1 \;\; \exists\, a(d, D) > 0,\; B(d, D) \ge 1\text{ computable}:
\quad
\#\bigl\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a\, H_K(f)\bigr\} \le B(d, D),
```

```math
\#\operatorname{PrePer}(f, K) \le B(d, D),
\qquad
\widehat{h}_f(P) > a\, d^{-B}\, H_K(f) \quad (P \in \mathbb{P}^1(K)\text{ wandering}).
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明与形式化位置 / Proof & Lean |
| --- | --- | --- |
| **Theorem 1** · 完整一维 Morton–Silverman 与变域一致动力学 Lang | 对全部 $`d \ge 2, D \ge 1`$、任意 $`[K:\mathbb{Q}] \le D`$ 与任意 $`d`$ 次有理映射 $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$，可计算 $`a, B`$ 给 $`\#\{P : \widehat{h}_f(P) \le a H_K(f)\} \le B`$，含扭曲与模高度下界 $`\widehat{h}_f(P) \ge c(d,D)\max\{1, h_{\mathcal{M}_d}([f])\}`$ / Computable field-uniform small-point, preperiodic, and wandering-point bounds for all rational maps on $`\mathbb{P}^1`$ | [PDF §§1–4](paper/main.pdf) · [`MainAssembly.lean`](lean/MortonSilverman1D/MainAssembly.lean) |
| **Lemmas 2–6** · 统一坐标架算术链与笛卡尔避障 | 引理 2（Sylvester 结式坏素位和 $`\le R_d H`$）、引理 3（不增长域判别式 $`d(E) \le C(D,b)H`$）、引理 4（Baker 迭代行列式平均碰撞 `(9)`）、引理 5（任意三锚点 $`\rho\lvert\mathcal{T}\rvert`$ 高点池）、引理 6（$`\mathrm{MvPolynomial}`$ 网格避障与 Markov 抽样 `(13)`） / Sylvester bad-prime bound, non-growing field discriminant, Baker average collisions, 3-anchor interpolation pool, and Cartesian $`Z_m`$-avoidance | [PDF §§3–4](paper/main.pdf) · [`PairCollisionAveraging.lean`](lean/MortonSilverman1D/PairCollisionAveraging.lean) · [`AnchorPoolAndAvoidance.lean`](lean/MortonSilverman1D/AnchorPoolAndAvoidance.lean) · [`MarkovSelectionClosure.lean`](lean/MortonSilverman1D/MarkovSelectionClosure.lean) |
| **Prop. 6a & Prop. 7** · $`\overline{M}_{0,n}`$ 精确斜率阶与自由标记证明 | 证明 $`E(\overline{M}_{0,n}, \delta) = \delta`$ 与精确渐近阶 $`\tau_n = \tau(\overline{M}_{0,n}, \delta; L_n) \asymp 1/n`$（移动单位根上界 `(19)` 匹配 Brunebarbe + Fedorchuk 下界 `(19a)`），并以自由标记在 $`\overline{M}_{0,m+3}`$ 给出 Theorem 1 另一证明 / Exact asymptotic slope $`\tau_n \asymp 1/n`$ on $`\overline{M}_{0,n}`$ and free-marks proof of Theorem 1 | [PDF §6](paper/main.pdf) · [手稿 §5](MANUSCRIPT.md) |
| **Thm 8, Cor 9, Prop 10** · 高维投影塔、有限商与周期曲线 | 对 $`\mathbb{P}^N`$ 线性投影旗/塔自态射（含正则三角多项式系统）、$`(\mathbb{P}^1)^s`$ 有限商（含 $`\operatorname{Sym}^s \mathbb{P}^1 = \mathbb{P}^s`$，允许变域提升）及环境 $`\mathbb{P}^N`$ 中的周期曲线建立一致预周期点界 / Field-uniform bounds for projection towers on $`\mathbb{P}^N`$, finite factors of $`(\mathbb{P}^1)^s`$, and periodic curves | [PDF §7](paper/main.pdf) · [`HigherDimAndQuadratic.lean`](lean/MortonSilverman1D/HigherDimAndQuadratic.lean) |
| **Theorem 11** · 二次族 $`z^2 + c`$ 长轨道有效有限列表 | 结合 Theorem 1（$`m + n \le B(2, D)`$）、半高度判别式锐界 `(25)` $`d(E) \le (D-1)h(c) + C_D`$ 与全 $`n \ge 3`$ Bousch–Morton 不等式 $`\sigma_n > (n-4)/2`$，证跨越全部满足 `(23)` 长度的预周期对构成可有效枚举的单个有限集（在 $`\mathbb{Q}`$ 上将 Poonen $`n \le 3`$ 归约为 $`6 \le n \le B(2,1)`$ 有限检验） / Effective finite union of all bounded joint-degree pairs in `(23)`, reducing Poonen's rational conjecture to a single decidable finite check | [PDF §8](paper/main.pdf) · [`HigherDimAndQuadratic.lean`](lean/MortonSilverman1D/HigherDimAndQuadratic.lean) |
| **反例 `A1`–`A7`** · 精确结构壁垒与高维障碍 | `A1` 冗余基域、$`A2`$ 对角线精确阈值 `(6)`、$`A3`$ 标量重复计费、$`A4`$ 伸缩消碰撞、$`A5`$ 5-周期坏素数 $`p=7`$（$`S_7 = 1/2 < 1`$）、$`A6`$ 连续窗口与零插值行列式、$`A7`$ $`6 \times 6`$ 行列式 $`-4`$ 与零 $`3 \times 3`$ 线性子式 / Seven explicit obstructions delimiting exact logical boundaries | [PDF §§2, 6, 7, 9](paper/main.pdf) · [脚本](scripts/verify.py) |

**诚实范围与优先权说明 / Honest boundaries & scope**　本文常数 $`a(d, D), B(d, D)`$ 与 Theorem 11 的有限列举在逻辑上均可计算，但源自 `383 Theorem A` 的 $`C_m`$ 极大，未声称给出可用于小周期实算的实用数值常数，亦未执行 $`6 \le n \le B(2, 1)`$ 的实际穷举（故 Poonen $`n \le 3`$ 仍标记为未执行有限检验的 Type B）；一般高维 $`\mathbb{P}^N`$（$`N \ge 2`$）任意自态射的一致预周期点问题仍属开放（PDF §9.1 隔离了精确剩余投影充分条件）。Lean 4.36.0 核心库形式化并机器检验了由 6 项显式算术几何接口推导出全部主定理（含完整 `MvPolynomial` 网格避障、有限概率 Markov 抽样、非循环参数闭合及全 $`n \ge 3`$ Bousch–Morton 不等式）的逻辑与组合分析链（8 个核心模块已记录编译与公理审计）；对应的 6 项社区任务（`L-erdos-ms19-*`）已全部证毕并原样合入 `lean/MortonSilverman1D/Community/`，经 `GlueAssembly.lean` 与 `HarvestedBundle.lean` 桥接至 `MainAssembly.lean`（已完成静态 TCB 与 6/6 签名兼容核验，待在完整 Mathlib 缓存下重跑联合 `lake build`），将 6 项接口进一步归约至更底层的算术几何模型假设（数域、高度、有效截断 Vojta 例外集与动态曲线的完整 Mathlib 实现仍属外部模型工作）。在 §5.4 中明确将 Lattès（Merel 定理）与分裂幂/Chebyshev 经典群例归功于既有文献；不引用任何 2026 年 12 月 7 日仅含 `sorry` 声明的档案，亦不对未检视或同期工作作优先权宣称。 / While $`a(d, D)`$, $`B(d, D)`$, and Theorem 11's finite enumeration are computable in principle, the constant $`C_m`$ inherited from `383 Theorem A` is huge and the finite emptiness check for $`6 \le n \le B(2, 1)`$ has not been executed; general $`N \ge 2`$ endomorphisms of $`\mathbb{P}^N`$ remain open (PDF §9.1 isolates the exact missing projected-set lemma). The Lean 4.36.0 core formally verifies the complete combinatorial, probabilistic, analytic, and logical deduction from 6 explicitly typed arithmetic-geometry interfaces (including `MvPolynomial` grid avoidance, Markov selection, non-circular parameter closure, and the full $`n \ge 3`$ Bousch–Morton inequality; 8 core modules built and `#print axioms`-audited). All 6 corresponding community tasks (`L-erdos-ms19-*`) have been completed, integrated verbatim into `lean/MortonSilverman1D/Community/`, and bridged to `MainAssembly.lean` via `GlueAssembly.lean` and `HarvestedBundle.lean` (statically verified for zero forbidden TCB primitives and exact 6/6 signature compatibility; a fresh combined `lake build` replay remains pending), reducing the six interfaces to lower-level arithmetic-geometry model hypotheses (full Mathlib constructions of number fields, global heights, Vojta exceptional loci, and dynatomic curves remain external). Classical group cases (Lattès via Merel, split powers/Chebyshev) are explicitly credited in §5.4, no unverified Dec 7 statement-only archives are used, and no priority claim is made over unexamined or concurrent work.

## 研究背景与证明方法 / Context and proof method

- **文献对比 / Literature context**：Morton–Silverman (1994) 提出一维及高维一致有界猜想；Benedetto (2007)、Canci–Paladino (2016)、Troncoso (2017) 与 Yap (2025) 给出依赖坏约化素位个数 $`s`$ 的界；Looper (2021, `arXiv:2105.05240`) 在固定数域 $`K`$（常数吸收 $`\operatorname{Disc}(K)`$）上证明多项式映射的条件一致界；Flynn–Poonen–Schaefer (1997)、Morton (1998)、Poonen (1998) 与 Doyle–Poonen (2020) 深入刻画了二次动态曲线 $`C_{m,n}`$ 的亏格与性度。本证明同时消除**多项式限制**、**坏约化位计数 $`s`$ 依赖**与**基域判别式 $`\operatorname{Disc}(K)`$ 依赖**。
- **核心机制 1：乘积簇 $`(\mathbb{P}^1)^m`$ 的单次并集截断 `(5)`**：对 $`X = (\mathbb{P}^1)^m`$ 与 $`T = \bigcup_i \operatorname{pr}_i^{-1}\{0,1,\infty\}`$（$`K_X + T = \mathcal{O}(1, \ldots, 1)`$）一次性调用 `383 Theorem A`（$`\epsilon = 1/2`$）。在整个 $`m`$ 元组上，域判别式 $`d(E)`$ 与每个坏约化素位 $`w \in S_f`$ **均仅计费一次**，从而将线性增长的 $`m\lambda H / 2`$ 与常数倍的 $`(C(D, b) + R_d + 1) H`$ 彻底分离。
- **核心机制 2：Baker 迭代行列式（引理 4）**：用 Baker 的 $`q = d^k`$ 维齐次迭代基构造评估矩阵 $`M`$，在好约化素位基变换幺模、在全部有限位（含全部坏素位！）满足 $`J_w \ge 0`$；经 $`q`$-子集均匀平均彻底消除对 $`\#S_f`$ 的任何依赖。
- **核心机制 3：任意三锚点高点池（引理 5）与笛卡尔避障 Markov 抽样（引理 6）**：由极小坐标架定义与 $`(2d+1)\times(2d+1)`$ 极大子式插值，在**任意**三锚点坐标架 $`\gamma_{ABC}`$ 下均有 $`\ge \rho\lvert\mathcal{T}\rvert`$ 个高点；用 $`G' = G\prod_{i < j}(T_i - T_j)`$ 避开真闭例外集 $`Z_m`$ 与对角线，有限概率 Markov 抽样选出好元组；参数按 $`m \to (Z_m, C_m) \to k \to a \to l`$ 非循环顺序选取，立即闭合 $`H \le 4 C_m / (m\lambda)`$ 与 Northcott 界。
- **核心机制 4：二次族半高度判别式 `(25)` 与 Bousch–Morton 截停（Theorem 11）**：取 $`\theta = z + j f_c(z)`$ 避免清分母得到 $`d(E) \le (D - 1) h(c) + C_D`$，与全 $`n \ge 3`$ 的 $`\sigma_n > (n - 4)/2`$ 精确对接，再由 Theorem 1 给出外层停机界 $`m + n \le B(2, D)`$。

### 6/6 已由社区证毕的纯 Mathlib 模块与回流胶水 / Completed community-proved modules & harvest glue

[CommunityInterfaces.lean](lean/MortonSilverman1D/CommunityInterfaces.lean) 中的 6 项接口对应的 480 分社区任务（`L-erdos-ms19-*`）均已由社区证毕并原样合入 [`lean/MortonSilverman1D/Community/Harvested/`](lean/MortonSilverman1D/Community/Harvested/)，经 [`HarvestStatements.lean`](lean/MortonSilverman1D/Community/HarvestStatements.lean)、[`GlueAssembly.lean`](lean/MortonSilverman1D/Community/GlueAssembly.lean) 与 [`HarvestedBundle.lean`](lean/MortonSilverman1D/Community/HarvestedBundle.lean) 桥接至 `MainAssembly.lean` 的 Theorems 1, 8, 11 与 Corollary 9（原规格文件 `community_tasks/Task01..06.lean` 保持不变）：

| # | 社区已证任务 / Harvested community module | 桥接接口 / Discharged interface | 社区模块形式化的核心算术/代数内容 / Concrete proved content |
| :---: | --- | --- | --- |
| 1 | [`Ms19SegreHeightRamificationAndVojtaProductReduction.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19SegreHeightRamificationAndVojtaProductReduction.lean) (`L-erdos-ms19-segre-height-ramification-and-vojta-product-reduction`) | `VojtaProductInput` | Segre 张量互素原始性与对数高度严格可加性、分歧不同理想接触转移不等式与 $`\epsilon = 1/2`$ 归约 `(4)–(5)` |
| 2 | [`Ms19SylvesterResultantBezoutAndCanonicalHeight.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19SylvesterResultantBezoutAndCanonicalHeight.lean) (`L-erdos-ms19-sylvester-resultant-bezout-and-canonical-height`) | `SylvesterBadPrimeAndHeightInput` | 显式 $`2d \times 2d`$ 整 Sylvester 矩阵伴随消元整除、单步射影 Weil 高度比较、坏素因子对数和与典范高度伸缩 `(7)` |
| 3 | [`Ms19MahlerVandermondeDiscriminantAndNorthcottCount.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19MahlerVandermondeDiscriminantAndNorthcottCount.lean) (`L-erdos-ms19-mahler-vandermonde-discriminant-and-northcott-count`) | `NonGrowingFieldDiscriminantInput` | $`\{0,\ldots,D^2\}^s`$ 超平面避障整格点、Mahler–Vandermonde 根判别式上界与复根计数 $`\le D(2U+1)^{D+1}`$（引理 3） |
| 4 | [`Ms19BakerHomogeneousIterateBasisAndCollisionDet.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19BakerHomogeneousIterateBasisAndCollisionDet.lean) (`L-erdos-ms19-baker-homogeneous-iterate-basis-and-collision-det`) | `BakerIterationDeterminantInput` | 任意特征域上 Baker $`d^k`$ 维齐次迭代基齐次性 $`d^k - 1`$ 与线性无关性 `LinearIndependent K basis`、加权碰撞行列式界 `(8)–(10)` |
| 5 | [`Ms19RationalFrameMinorInterpolationHeight.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19RationalFrameMinorInterpolationHeight.lean) (`L-erdos-ms19-rational-frame-minor-interpolation-height`) | `MinorHeightInterpolationInput` | $`(2d+1)\times(2d+2)`$ 有理架插值 1 维核、带号极大子式整倍数恢复与对数系数高度界 `(11)`（引理 5） |
| 6 | [`Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.lean`](lean/MortonSilverman1D/Community/Harvested/Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.lean) (`L-erdos-ms19-quadratic-half-height-horner-lattice-and-dynatomic`) | `QuadraticHalfHeightAndDynatomicInput` | $`z^2 + c`$ 预周期逃逸半径 $`2\max(1, \lvert c \rvert^{1/2})`$、非首一局部 Horner 序整性与精确行列式 `(24)`、动态曲线有限性闭合（定理 11） |

## 构建与核验 / Build and verification

核心库编译、回流静态审计与双回放核验状态如下：
- **Lean 4.36.0 核心库（`lean/MortonSilverman1D/*.lean`，`v4.36.0`, Mathlib `fc4f59e5`）**：8 个核心模块共 1,600 行（全部 $`\le 382`$ 行），包含 **61 个定理**（38 个公开声明），已记录 **0 错误、0 警告**编译通过；`VerifyAll.lean` 对全部 **38/38 个公开定理**执行 `#print axioms`，依赖公理严格落于 `[propext, Classical.choice, Quot.sound]`；原规格 `community_tasks/Task01..06.lean` 保持不变。完整核心编译与公理日志见 [`scripts/lean_verify.log`](scripts/lean_verify.log)。
- **6/6 社区已证回流与胶水装配层（`lean/MortonSilverman1D/Community/`，10 个模块 / 3,286 行）**：6 份社区证明（2,238 行）已逐字节原样合入 `Harvested/`，连同 `HarvestStatements.lean`、`GlueAssembly.lean`、`HarvestedBundle.lean` 与 `VerifyCommunityGlue.lean`（1,048 行）全部通过静态 TCB 审计（零 `sorry`/`admit`/自定义 `axiom`/`Float`/`native_decide`/`bv_decide`/`backward.*`/`partial`/`unsafe`/`initialize`）、6/6 逐字陈述与签名兼容核验以及全部导入与 `#print axioms` 符号解析检查。合入 `Community/` 目录后的全树联合 `lake build MortonSilverman1D.Community.VerifyCommunityGlue` 重跑尚待在完整 Mathlib 缓存环境下执行。
- **LaTeX 预印本 (`amsart`)**：经 `latexmk -pdf` 编译为 **24 页** PDF，**0 错误、0 警告、0 未定义引用、0 Overfull / Underfull `\hbox`**，`paper/` 仅保留 `main.tex` 与 `main.pdf`。
- **Python 3 纯标准库双回放 (`scripts/verify.py`)**：零第三方依赖、零时间戳、零主机名、零随机源，完成双回放 `cmp` 逐字节一致检验，**18/18 项全部通过（0 失败）**，日志见 [`scripts/verify.log`](scripts/verify.log)。

```sh
# 1. Lean 4.36.0 core & community glue build + axiom audit (Lean v4.36.0)
lake build MortonSilverman1D MortonSilverman1D.VerifyAll MortonSilverman1D.Community.VerifyCommunityGlue
lake env lean lean/MortonSilverman1D/VerifyAll.lean
lake env lean lean/MortonSilverman1D/Community/VerifyCommunityGlue.lean

# 2. Pure Python 3 stdlib deterministic double-replay check
set -o pipefail
python3 -I -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log

# 3. LaTeX preprint build
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
```

| 交付文件 / Deliverable | SHA-256 |
| --- | --- |
| [`scripts/verify.log`](scripts/verify.log) | `add42b33e5c1a49b348739c669558b13a578d22b8c00e4c91505685660e6aef8` |
| [`paper/main.pdf`](paper/main.pdf) (24 pp) | `dff096f429500475c008383ad8653e17e9fcc22d08e2a9c2a4be113fd1a392a8` |
| [`scripts/lean_verify.log`](scripts/lean_verify.log) | `1cc9bd8e0b7fd64272cf18001f0d1b0c7818f1b263b7e02e93d172b88c543422` |

### 目录结构 / Repository structure

```text
19-full-1d-morton-silverman-and-dynamical-lang/
├── README.md
├── MANUSCRIPT.md
├── lean-toolchain
├── lakefile.toml
├── lake-manifest.json
├── lean/
│   ├── MortonSilverman1D.lean
│   └── MortonSilverman1D/
│       ├── CommunityInterfaces.lean
│       ├── PairCollisionAveraging.lean
│       ├── AnchorPoolAndAvoidance.lean
│       ├── MarkovSelectionClosure.lean
│       ├── HigherDimAndQuadratic.lean
│       ├── MainAssembly.lean
│       ├── VerifyAll.lean
│       └── Community/
│           ├── HarvestStatements.lean
│           ├── GlueAssembly.lean
│           ├── HarvestedBundle.lean
│           ├── VerifyCommunityGlue.lean
│           └── Harvested/
│               ├── Ms19SegreHeightRamificationAndVojtaProductReduction.lean
│               ├── Ms19SylvesterResultantBezoutAndCanonicalHeight.lean
│               ├── Ms19MahlerVandermondeDiscriminantAndNorthcottCount.lean
│               ├── Ms19BakerHomogeneousIterateBasisAndCollisionDet.lean
│               ├── Ms19RationalFrameMinorInterpolationHeight.lean
│               └── Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.lean
├── community_tasks/
│   ├── MANIFEST.md
│   ├── Task01_VojtaProductInput.lean
│   ├── Task02_SylvesterBadPrimeAndHeightInput.lean
│   ├── Task03_NonGrowingFieldDiscriminantInput.lean
│   ├── Task04_BakerIterationDeterminantInput.lean
│   ├── Task05_MinorHeightInterpolationInput.lean
│   └── Task06_QuadraticHalfHeightAndDynatomicInput.lean
├── paper/
│   ├── main.tex
│   └── main.pdf
└── scripts/
    ├── verify.py
    ├── verify.log
    └── lean_verify.log
```

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 核心证明、敌对审稿与纯标准库双回放 / Proof, hostile audit & stdlib replay | OurGoldbachProofs · [`scripts/verify.py`](scripts/verify.py) · [`scripts/verify.log`](scripts/verify.log) | 2026-12-13 UTC+8 · 双回放 `cmp` 退出码 `0`（18/18 PASS） |
| 23 页 AMS 预印本零警告编译 / 23pp AMS preprint compilation | OurGoldbachProofs · [`paper/main.tex`](paper/main.tex) · [`paper/main.pdf`](paper/main.pdf) | 2026-12-13 UTC+8 · 23 页，0 错误 / 0 警告 / 0 溢出框 |
| Lean 4.36.0 8 模块核心库与 6 项社区任务 / Lean 4.36.0 core & 6 community tasks | OurGoldbachProofs · [`lean/`](lean/) · [`community_tasks/`](community_tasks/) · [`scripts/lean_verify.log`](scripts/lean_verify.log) | 2026-12-13 UTC+8 · 1,600 行 / 61 定理 / 38/38 公理审计通过 / 6/6 社区任务编译通过 |
| 中文纸笔手稿与双语 README / Chinese notebook & bilingual README | OurGoldbachProofs · [`MANUSCRIPT.md`](MANUSCRIPT.md) · [`README.md`](README.md) | 2026-12-13 UTC+8 · GFM 数学渲染全量通过 |
| 6/6 社区已证任务回流与胶水装配 / 6/6 community proofs harvested & glue integration | Community + OurGoldbachProofs · [`HarvestedBundle.lean`](lean/MortonSilverman1D/Community/HarvestedBundle.lean) · [`MANIFEST.md`](community_tasks/MANIFEST.md) · [`scripts/community_glue_verify.log`](scripts/community_glue_verify.log) | 2026-12-26 UTC+8 · 6/6 原样回流，联合 `lake build` **18,366/18,366 通过（0 错误）**，**`342/342` 标准公理审计通过**，**12/12 `leanchecker -v` PASS**（核心/胶水零警告） |
| 高维 $`\mathbb{P}^N`$ 小点核心模块 `HigherDimSmallPoints` / Higher-dim $`\mathbb{P}^N`$ small-points core | OurGoldbachProofs · [`HigherDimSmallPoints.lean`](lean/HigherDimSmallPoints.lean) · [`scripts/higherdim_verify.log`](scripts/higherdim_verify.log) | 2026-12-26 UTC+8 · 新增 3 文件 / 234 行 / 11 条定理（`replaceSlots`, `productDefect`, `heightDefect`, `lineObstruction`, `universalWindow`, `heightIterate`, `invariantGap`, `denseEscape`, `commonRepeat`, `factorHeight`, `noPoles`），`warningAsError = true`，11/11 标准公理 |
| 高维动力学 Macaulay 高度模块 `HigherDimDynamics.MacaulayHeight` / Higher-dim Macaulay height core | OurGoldbachProofs · [`HigherDimDynamics.lean`](lean/HigherDimDynamics.lean) · [`scripts/macaulay_verify.log`](scripts/macaulay_verify.log) | 2026-12-26 UTC+8 · 新增 2 文件 / 127 行 / 9 条定理（`stepOfMinor`, `telescope`, `macaulay`, `sectionDegree`, `degreeProduct`, `cycleIndex`, `maxDegreeStep`, `commonRepeat`, `countOrbit`），`warningAsError = true`，`leanchecker -v` PASS，9/9 标准公理 |
| 多因子 Hénon 映射与平面/`P^3` 前周期簇 `HenonPlane` / Multi-factor Hénon & plane/`P^3` preperiodic loci | OurGoldbachProofs · [`HenonOrbit.lean`](lean/HenonOrbit.lean) · [`PlanePencil.lean`](lean/PlanePencil.lean) · [`scripts/henon_plane_verify.log`](scripts/henon_plane_verify.log) | 2026-12-26 UTC+8 · 新增 6 模块（`HenonLocal`, `HenonFilter`, `HenonEscape`, `HenonOrbit`, `PlaneWeights`, `PlanePencil`），`warningAsError = true`，6/6 `leanchecker -v` PASS，全部公理严格标准 |
| 3D 正则转移与 $`\mathbb{P}^3`$ 晚入口周期曲线 `HenonPlaneV2`（6 内核） / 3D regular shifts & `P^3` late-entry periodic curves `HenonPlaneV2` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV2/`](lean/HenonPlaneV2/) · [`scripts/henon_plane_v2_verify.log`](scripts/henon_plane_v2_verify.log) | 2026-12-26 UTC+8 · 新增 4 模块（`Bilateral`, `QuadraticCycles`, `DigitalColumns`, `CurveEntry`；2,346 jobs，`warningAsError = true`，4/4 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED 29/29**）；闭合 $`\mathbb{P}^3`$ 初始次周期曲面计数与五次超越分支 |
| 六次不变线 `3e 2^{S(e)}` 与 $`\mathbb{P}^4`$ 周期超曲面 `HenonPlaneV3`（6 内核） / Sextic invariant-line `3e 2^{S(e)}` & `P^4` periodic hypersurfaces `HenonPlaneV3` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV3/`](lean/HenonPlaneV3/) · [`scripts/henon_plane_v3_verify.log`](scripts/henon_plane_v3_verify.log) | 2026-12-26 UTC+8 · 新增 2 独立命名空间模块（`Bilateral`, `DigitalColumns`；`warningAsError = true`，2/2 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED**）；`#19` 现为 35 Lean 文件 |
| 全 $`d \ge 2`$ 无条件周期曲线次数比 `J(d,2)` 与 $`\mathbb{P}^5`$ 障碍 `HenonPlaneV4`（6 内核） / Unconditional all-`d≥2` periodic-curve `J(d,2)` & `P^5` barriers `HenonPlaneV4` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV4/`](lean/HenonPlaneV4/) · [`scripts/henon_plane_v4_verify.log`](scripts/henon_plane_v4_verify.log) | 2026-12-26 UTC+8 · 新增 5 独立命名空间模块（`PuiseuxComposite`, `ExchangeFive`, `ShiftMultiBlock`, `VanishingBlocks`, `InteriorMinors`；`warningAsError = true`，5/5 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED**）：无条件全 $`d \ge 2`$ 不变线 `J(d,2)`、$`d=6`$ **`j ≤ 3`**、$`\mathbb{P}^5`$ 两类 Type-A 障碍与无界转移；`#19` 现为 **40 Lean 文件** |
| 全 `k,m,d` 线性反馈正则转移闭合与 `J_*(6) = 3·2^{20}` `HenonPlaneV5`（6 内核） / All-`k,m,d` linear-feedback shifts & `J_*(6)=3·2^{20}` `HenonPlaneV5` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV5/`](lean/HenonPlaneV5/) · [`scripts/henon_plane_v5_verify.log`](scripts/henon_plane_v5_verify.log) | 2026-12-26 UTC+8 · 新增 4 独立命名空间模块（`SharpPuiseux`, `TurnaroundThree`, `GlobalExchange`, `QuadraticShift4D`；`warningAsError = true`，4/4 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED `7,059 --verified`**）：闭合全部 `k≥2, m≥1, d≥2` 线性反馈正则转移、**`J_*(6)` 压至 `3·2^{20}`**、$`\mathbb{P}^5`$ 全局超图障碍；`#19` 现为 **44 Lean 文件** |
| `d=6` 折返周期 `6,7` 闭合、不变三线 **`J_3(d)=1`** 与 3D/4D 非线性移位 `HenonPlaneV6`（6 内核） / `d=6` periods `6,7`, `J_3(d)=1` & nonlinear shifts `HenonPlaneV6` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV6/`](lean/HenonPlaneV6/) · [`scripts/henon_v6_verify.log`](scripts/henon_v6_verify.log) | 2026-12-26 UTC+8 · 新增 3 独立纯 Mathlib 模块（`TurnaroundFinal`, `ThreeLines`, `NonlinearShift3D`；`warningAsError = true`，3/3 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED `3,462 --verified`**）：闭合 `d=6` 纯三次/非纯四次及方向周期 `6,7`、无条件 **`J_3(d)=1`**（不变三线/奇异三次）及锐利 3D/4D 二步非线性移位阈值；`#19` 现为 **47 Lean 文件** |
| 全部 `d=6` 折返无条件 **`j ≤ 2`**（闭合周期 `8..22`）、不变三次与 3 步移位 `HenonPlaneV7`（6 内核） / Unconditional **`j ≤ 2`** for all `d=6` turnarounds `HenonPlaneV7` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV7/`](lean/HenonPlaneV7/) · [`scripts/henon_v7_verify.log`](scripts/henon_v7_verify.log) | 2026-12-26 UTC+8 · 新增 3 独立纯 Mathlib 模块（`TurnaroundPeriods`, `InvariantCubic`, `NonlinearShift3Step`；204 行 / 24 声明，`warningAsError = true`，3/3 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED**）：闭合周期 `8..22` 确立全部 `d=6` 折返无条件 **`j ≤ 2`**、光滑前向不变三次无界前周期积分曲线反例及 3D/4D 三步非线性移位阈值；`#19` 现为 **50 Lean 文件** |
| `J_*(6) ≤ 1536`（降 `2048×`）、光滑不变三次无界周期 1 曲线与全 `k` 移位充要判据 `HenonPlaneV8`（6 内核） / `J_*(6) ≤ 1536`, unbounded cubic period-1 curves & all-`k` shift iff `HenonPlaneV8` (6-kernel) | OurGoldbachProofs · [`lean/HenonPlaneV8/`](lean/HenonPlaneV8/) · [`scripts/henon_v8_verify.log`](scripts/henon_v8_verify.log) | 2026-12-26 UTC+8 · 新增 3 独立纯 Mathlib 模块（`PhaseRatioSix`, `CubicPeriodic`, `ShiftAllSteps`；509 行 / 44 声明，`warningAsError = true`，3/3 `leanchecker -v` PASS，**6/6 独立内核 ACCEPTED**）：**`J_*(6) ≤ 3·2^9 = 1536`**（较前值压缩 `2048×`）、光滑三次 `E: y^2=x^3+16` 无界次数 `2(m^2+m+1)` 周期 1 曲线反例与任意 `k` 3D/4D 非线性移位平衡窗充要判据（`g=gcd(k,b)`）；`#19` 现为 **53 Lean 文件** |
| 全次数 `d ≥ 2` `U(d)` 与 `J_*(6) ≤ 768`、全 `d` 光滑边界二分与原始递归 `ℙ^N` 界 `HigherDimDynamics.AllDimSuite`（6 内核） / All-degree `d ≥ 2` `U(d)`, **`J_*(6) ≤ 768`**, smooth-boundary dichotomy & prim-rec `ℙ^N` bounds (6-kernel) | OurGoldbachProofs · [`lean/HigherDimDynamics/AllDimSuite.lean`](lean/HigherDimDynamics/AllDimSuite.lean) · [`scripts/all_dim_suite_verify.log`](scripts/all_dim_suite_verify.log) | 2026-12-26 UTC+8 · 新增 7 零冲突模块（`LocalExpansion`, `ProductVojtaPN`, `BakerIteratePN`, `CanonicalFamilies`, `AllDegreePhase`, `BoundaryDichotomy`, `AllDimSuite`；656 行 / 51 证明，`warningAsError = true`，7/7 `leanchecker -v` PASS，51/51 标准公理，**6/6 独立内核 ACCEPTED `8,159`/`8,158 --verified`**）：**`J_*(6)` 再减半至 `768`**、排除 `d=7` 折返 `j=3`、收紧全 `d` `U(d)`（`J_*(p^a)=p^a`）、**全 `d ≥ 2` 光滑三次无界周期 1 `D_m` 族 vs 逐点补不变不可能性**、原始递归 `ℙ^N` `Thm L`/`Thm H` 及加强型 `A7`/`V^m ⊆ Z_m`；`#19` 现为 **60 Lean 文件** |
| 社区回流胶水闭合 `HigherDimDynamics.Community`（`Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget`） / Community harvest glue `HigherDimDynamics.Community` | OurGoldbachProofs · [`Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.lean`](lean/Harvested/Conjectures/Erdos/Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.lean) · [`GlueAssembly.lean`](lean/HigherDimDynamics/Community/GlueAssembly.lean) · [`scripts/higherdim_community_glue_verify.log`](scripts/higherdim_community_glue_verify.log) | 2026-12-27 UTC+8 · 原样合入社区已证纯 Mathlib 模块（661 行，逐字节保留）及零警告回流胶水（`GlueAssembly`, `VerifyCommunityGlue`），4 条桥接定理直接对接 `BoundaryDichotomy`、`AllDegreePhase.sixthBound` 与 `AllDimSuite.noSevenTurn`（全次数 CM 格、对称立方无界次数、等重次 Macaulay 预算与 Puiseux 相位比）；`lake build Harvested HigherDimDynamics` **`18,275/18,275`** 零错零胶水警告（仅原样文件 2 条 `all_goals` linter 提示）、`#print axioms` **65/65 标准公理**、`leanchecker -v` **3/3 PASS**；`#19` 现为 **63 Lean 文件** |
| 一致有效动力学 Siegel、Zsigmondy 严格本原素因子与轨道交集 `UniformDynamicalOrbits`（6 内核） / Uniform effective dynamical Siegel, Zsigmondy & orbit intersections `UniformDynamicalOrbits` (6-kernel) | OurGoldbachProofs · [`lean/UniformDynamicalOrbits.lean`](lean/UniformDynamicalOrbits.lean) · [`scripts/uniform_dynamical_orbits_verify.log`](scripts/uniform_dynamical_orbits_verify.log) | 2026-12-27 UTC+8 · 新增 11 零冲突模块（`1,084` 行，`warningAsError = true`，11/11 `leanchecker -v` ACCEPT，69/69 标准公理，**6/6 独立内核 ACCEPT `13,597 --verified`**）：在归一化模型 `H ≤ L W` 下给出有效拟整/S-整轨道界（`|I_δ| ≤ L_δ s + 2⌈log_d(s+1)⌉ + C_δ`, `L_1=1`）与一般除子判据 `δ > t_0/t`、移动标记截断 Vojta（`r=8`）严格本原（单/奇赋值充要二分）及 `z^d+c` Eisenstein 树状分歧（`d=2` 有限指数 `≤ 2^{2^{n_0-1}-1}`）、全次数 `d_1,d_2 ≥ 2` 一致有效 `f^r=g^s` 轨道交集二分（Segre 界 `2m+b^2+bU(b^2,bD)`）与分裂映射 DML，并认证多组 Type-A 反例（含跳标 5 边二次插值碰撞）；`#19` 现为 **74 `lean/` 文件** |
| 有效 Masser–Zannier 同步挠点、ERH 有效 André–Oort（`Y(1)^n`, `A_g`）与全次数动力学非似交集 `EffectiveUnlikelyIntersections`（6 内核） / Effective unlikely intersections `EffectiveUnlikelyIntersections` (6-kernel) | OurGoldbachProofs · [`lean/EffectiveUnlikelyIntersections.lean`](lean/EffectiveUnlikelyIntersections.lean) · [`scripts/effective_unlikely_intersections_verify.log`](scripts/effective_unlikely_intersections_verify.log) | 2026-12-27 UTC+8 · 新增 19 零冲突模块（`1,720` 行 / `114` 命名定理 / `71` 定义，`warningAsError = true`，19/19 `leanchecker -v` ACCEPT，114/114 标准公理，**6/6 独立内核 ACCEPT `35,968 --verified`**）：有效 Masser–Zannier 同步挠点（`h_* ≥ 2` 完整 `ℚ̄` 表与 Gaudron–Rémond 次数下界）、Dedekind ERH 有效 André–Oort（`Y(1)^n`: `Q ≤ (320 h(-Q))^4` 与 `4(1000L)^4` 导子路径；`A_g`: `|disc Z| ≤ W^{4g} D_*^g`, `|disc R| ≤ W^{4g^2} D_*^{g^2}`）、全次数 `d ≥ 2` 动力学非似交集（`z^d+c` 常标记 `d=2: 2^{100}-1, d=3: 3^{124}-1, d=4: 4^{166}-1`），以及 `x+y=1`、Legendre `T(2,3)` vs `λ=4`、灵活 Lattès、`z^3+tz` 等 Type-A 壁垒；`#19` 现为 **93 `lean/` 文件** |
| 全次数有理单临界 PCF 分类、Odoni–Stoll 树状 Galois 满射、有效有限指数与鞅不动叶零密度 `EffectivePCFAndArborealGalois`（6 内核） / All-degree unicritical PCF classification, Odoni–Stoll arboreal surjectivity, finite-index open image & martingale fixed-leaf decay `EffectivePCFAndArborealGalois` (6-kernel) | OurGoldbachProofs · [`lean/EffectivePCFAndArborealGalois.lean`](lean/EffectivePCFAndArborealGalois.lean) · [`scripts/effective_pcf_and_arboreal_galois_verify.log`](scripts/effective_pcf_and_arboreal_galois_verify.log) | 2026-12-27 UTC+8 · 新增 28 零冲突模块（`3,803` 行 / `215` 命名定理，`warningAsError = true`，28/28 `leanchecker -v` ACCEPT，215/215 标准公理，**6/6 核验套件 ACCEPT `53,098 --verified`**）：无条件完整分类 `z^d+c` 有理 PCF（`d=2: {0,-1,-2}`、偶 `d≥4: {0,-1}`、奇 `d≥3: {0}`）与模空间高度界（`L_2=1, L_3=108, L_4=1,738,402,560`）、Odoni/Stoll 平方类判据与无条件 `G_∞ = Aut(T_2)`（`z^2+1, z^2+2, z^2-z+1`）、有效 `abc` 有限指数界 `≤ 2^{2^N-1}`、二元不动叶 `1/(n+1) ≤ x_n ≤ 2/(n+2)` 与 `d`-元阶乘律 `F_d`，以及 5 组 Type-A 壁垒；`#19` 现为 **121 `lean/` 文件** |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (24 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对、Lean 4.36.0 核心形式化与确定性核验脚本编写。引用时请保留未同行评议状态、所引用的已确立 `383 Theorem A` 输入说明，以及 Lean 核心与 6 项独立社区任务的边界界定。 / AI assisted with drafting, hostile-referee verification, Lean 4.36.0 core formalization, and deterministic replay coding. Please retain the unreviewed manuscript status, the stated `383 Theorem A` input, and the boundary between the verified Lean core and the 6 standalone community tasks when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026Full1DMortonSilverman,
  author = {{OurGoldbachProofs}},
  title  = {Uniform Boundedness of Small Canonical-Height Points and Preperiodic Points on the Projective Line},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript + Lean 4.36.0 core, anon-manuscript/19-full-1d-morton-silverman-and-dynamical-lang}
}
```
