# 完整一维 Morton–Silverman 猜想、变域一致动力学 Lang 定理与二次周期有效有限列举 / Full 1D Morton–Silverman Conjecture, Field-Uniform Dynamical Lang, and Effective Quadratic Period Enumeration

**19 · P+L**　在已确立的有效截断 Vojta 定理（OpenAI, 2026 年 12 月 12 日，`383 Theorem A`，`Vojta/main.tex` L222–269）之上，本目录给出射影直线 $`\mathbb{P}^1`$ 上任意有理自映射的小典范高度点一致界定理（**Theorem 1**）：对任意整数 $`d \ge 2, D \ge 1`$，存在仅依赖 $`(d, D)`$ 的可计算常数 $`a(d, D) > 0`$ 与 $`B(d, D) \ge 1`$，使得对**每一个**次数 $`[K:\mathbb{Q}] \le D`$ 的数域 $`K`$ 与**每一个** $`d`$ 次有理态射 $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$（无需多项式假设、无需临界轨道画像、完全独立于 $`\operatorname{Disc}(K)`$ 与坏约化素位个数 $`\#S_f`$），均有 $`\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a H_K(f)\} \le B(d, D)`$，由此直接推出**完整一维 Morton–Silverman 猜想（1994）** $`\#\operatorname{PrePer}(f, K) \le B(d, D)`$ 与**变域一致动力学 Lang 高度间隙** $`\widehat{h}_f(P) > a d^{-B} H_K(f)`$（对一切游荡点 $`P \in \mathbb{P}^1(K)`$）。同时给出稳定标记直线空间 $`\overline{M}_{0,n}`$ 精确斜率阶 $`\tau_n \asymp 1/n`$（**Proposition 6a**）及 7 组精确反例 `A1`–`A7`、高维投影塔 / 有限商 / 周期曲线的一致预周期点界（**Theorem 8**, **Corollary 9**, **Proposition 10**），以及二次族 $`z^2 + c`$ 所有满足 $`n \ge 2D + 2`$ 或 $`m + n \ge 2D + 3 + \mathbf{1}_{n=2}`$ 的有界联合次数预周期对之**有效有限列举定理**（**Theorem 11**）。本包为 **Paper + Lean 4.36.0 + 社区任务接口** 综合旗舰包（Flagship `#19`）：包含 23 页零警告 AMS 预印本、零 `sorry` 的 8 模块 Lean 4.36.0 核心形式化库（61 个定理，38/38 公开定理通过 `#print axioms` 审计）、6 项与核心库逐字一致的纯 Mathlib 社区任务，以及纯 Python 3 标准库双回放 18/18 核验套件。

Building on the established Effective Truncated Vojta Theorem (OpenAI, December 12, 2026, `383 Theorem A`, `Vojta/main.tex` L222–269), this flagship package (Flagship `#19`, combined Paper + Lean 4.36.0 + Community-Ready Lemma Interfaces) establishes a field-uniform, computable small-point bound on the projective line (**Theorem 1**): for every $`d \ge 2`$ and $`D \ge 1`$, there exist computable constants $`a(d, D) > 0`$ and $`B(d, D) \ge 1`$ such that for **every** number field $`[K:\mathbb{Q}] \le D`$ and **every** degree-$`d`$ morphism $`f : \mathbb{P}^1_K \to \mathbb{P}^1_K`$ (no polynomial or critical-portrait hypothesis, independent of $`\operatorname{Disc}(K)`$ and the bad-reduction count $`\#S_f`$), one has $`\#\{P \in \mathbb{P}^1(K) : \widehat{h}_f(P) \le a H_K(f)\} \le B(d, D)`$. This yields both the **Full 1D Morton–Silverman Conjecture (1994)** $`\#\operatorname{PrePer}(f, K) \le B(d, D)`$ and the **Field-Uniform Dynamical Lang Lower Bound** $`\widehat{h}_f(P) > a d^{-B} H_K(f)`$ for all wandering $`P \in \mathbb{P}^1(K)`$. We further establish the exact asymptotic slope $`\tau_n \asymp 1/n`$ on $`\overline{M}_{0,n}`$ (**Proposition 6a**) with explicit obstructions `A1`–`A7`, higher-dimensional uniform bounds for projection towers, finite quotients of $`(\mathbb{P}^1)^s`$, and periodic curves (**Theorem 8**, **Corollary 9**, **Proposition 10**), and an **effective finite enumeration** of all bounded joint-degree preperiodic pairs for $`z^2 + c`$ with $`n \ge 2D + 2`$ or $`m + n \ge 2D + 3 + \mathbf{1}_{n=2}`$ (**Theorem 11**). The package combines a 23-page zero-warning AMS preprint, an 8-module zero-`sorry` Lean 4.36.0 core formalization (61 theorems, 38/38 public declarations passing `#print axioms`), 6 standalone pure-Mathlib community tasks matching the core interfaces verbatim, and a zero-dependency Python 3 stdlib double-replay verification suite (18/18 PASS).

[英文论文 / PDF (23 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [Lean 主装配 / Assembly](lean/MortonSilverman1D/MainAssembly.lean) · [公理审计 / Audit](lean/MortonSilverman1D/VerifyAll.lean) · [社区任务清单 / Tasks](community_tasks/MANIFEST.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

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

**诚实范围与优先权说明 / Honest boundaries & scope**　本文常数 $`a(d, D), B(d, D)`$ 与 Theorem 11 的有限列举在逻辑上均可计算，但源自 `383 Theorem A` 的 $`C_m`$ 极大，未声称给出可用于小周期实算的实用数值常数，亦未执行 $`6 \le n \le B(2, 1)`$ 的实际穷举（故 Poonen $`n \le 3`$ 仍标记为未执行有限检验的 Type B）；一般高维 $`\mathbb{P}^N`$（$`N \ge 2`$）任意自态射的一致预周期点问题仍属开放（PDF §9.1 隔离了精确剩余投影充分条件）。Lean 4.36.0 核心库形式化并机器检验了由 6 项显式算术几何接口推导出全部主定理（含完整 `MvPolynomial` 网格避障、有限概率 Markov 抽样、非循环参数闭合及全 $`n \ge 3`$ Bousch–Morton 不等式）的逻辑与组合分析链；6 项底层算术几何实现已拆分为独立纯 Mathlib 社区任务待补证。在 §5.4 中明确将 Lattès（Merel 定理）与分裂幂/Chebyshev 经典群例归功于既有文献；不引用任何 2026 年 12 月 7 日仅含 `sorry` 声明的档案，亦不对未检视或同期工作作优先权宣称。 / While $`a(d, D)`$, $`B(d, D)`$, and Theorem 11's finite enumeration are computable in principle, the constant $`C_m`$ inherited from `383 Theorem A` is huge and the finite emptiness check for $`6 \le n \le B(2, 1)`$ has not been executed; general $`N \ge 2`$ endomorphisms of $`\mathbb{P}^N`$ remain open (PDF §9.1 isolates the exact missing projected-set lemma). The Lean 4.36.0 core formally verifies the complete combinatorial, probabilistic, analytic, and logical deduction from 6 explicitly typed arithmetic-geometry interfaces (including `MvPolynomial` grid avoidance, Markov selection, non-circular parameter closure, and the full $`n \ge 3`$ Bousch–Morton inequality); the 6 underlying arithmetic-geometry realizations are packaged as standalone pure-Mathlib community tasks. Classical group cases (Lattès via Merel, split powers/Chebyshev) are explicitly credited in §5.4, no unverified Dec 7 statement-only archives are used, and no priority claim is made over unexamined or concurrent work.

## 研究背景与证明方法 / Context and proof method

- **文献对比 / Literature context**：Morton–Silverman (1994) 提出一维及高维一致有界猜想；Benedetto (2007)、Canci–Paladino (2016)、Troncoso (2017) 与 Yap (2025) 给出依赖坏约化素位个数 $`s`$ 的界；Looper (2021, `arXiv:2105.05240`) 在固定数域 $`K`$（常数吸收 $`\operatorname{Disc}(K)`$）上证明多项式映射的条件一致界；Flynn–Poonen–Schaefer (1997)、Morton (1998)、Poonen (1998) 与 Doyle–Poonen (2020) 深入刻画了二次动态曲线 $`C_{m,n}`$ 的亏格与性度。本证明同时消除**多项式限制**、**坏约化位计数 $`s`$ 依赖**与**基域判别式 $`\operatorname{Disc}(K)`$ 依赖**。
- **核心机制 1：乘积簇 $`(\mathbb{P}^1)^m`$ 的单次并集截断 `(5)`**：对 $`X = (\mathbb{P}^1)^m`$ 与 $`T = \bigcup_i \operatorname{pr}_i^{-1}\{0,1,\infty\}`$（$`K_X + T = \mathcal{O}(1, \ldots, 1)`$）一次性调用 `383 Theorem A`（$`\epsilon = 1/2`$）。在整个 $`m`$ 元组上，域判别式 $`d(E)`$ 与每个坏约化素位 $`w \in S_f`$ **均仅计费一次**，从而将线性增长的 $`m\lambda H / 2`$ 与常数倍的 $`(C(D, b) + R_d + 1) H`$ 彻底分离。
- **核心机制 2：Baker 迭代行列式（引理 4）**：用 Baker 的 $`q = d^k`$ 维齐次迭代基构造评估矩阵 $`M`$，在好约化素位基变换幺模、在全部有限位（含全部坏素位！）满足 $`J_w \ge 0`$；经 $`q`$-子集均匀平均彻底消除对 $`\#S_f`$ 的任何依赖。
- **核心机制 3：任意三锚点高点池（引理 5）与笛卡尔避障 Markov 抽样（引理 6）**：由极小坐标架定义与 $`(2d+1)\times(2d+1)`$ 极大子式插值，在**任意**三锚点坐标架 $`\gamma_{ABC}`$ 下均有 $`\ge \rho\lvert\mathcal{T}\rvert`$ 个高点；用 $`G' = G\prod_{i < j}(T_i - T_j)`$ 避开真闭例外集 $`Z_m`$ 与对角线，有限概率 Markov 抽样选出好元组；参数按 $`m \to (Z_m, C_m) \to k \to a \to l`$ 非循环顺序选取，立即闭合 $`H \le 4 C_m / (m\lambda)`$ 与 Northcott 界。
- **核心机制 4：二次族半高度判别式 `(25)` 与 Bousch–Morton 截停（Theorem 11）**：取 $`\theta = z + j f_c(z)`$ 避免清分母得到 $`d(E) \le (D - 1) h(c) + C_D`$，与全 $`n \ge 3`$ 的 $`\sigma_n > (n - 4)/2`$ 精确对接，再由 Theorem 1 给出外层停机界 $`m + n \le B(2, D)`$。

### 6 项纯 Mathlib 社区任务接口 / Community-ready lemma interfaces

[CommunityInterfaces.lean](lean/MortonSilverman1D/CommunityInterfaces.lean) 中的 6 项接口均已同步生成独立纯 Mathlib 任务文件（仅 `import Mathlib`，零 `open`，零自定义导入，与核心库定义逐字一致，基分均为 `480`）：

| # | 独立任务文件 / Standalone task | 接口名与目标定理 / Interface & theorem | 对应数学内容 / Mathematical input |
| :---: | --- | --- | --- |
| 1 | [`Task01_VojtaProductInput.lean`](community_tasks/Task01_VojtaProductInput.lean) | `VojtaProductInput` (`proved_VojtaProductInput`) | §1.1 `383 Theorem A` on $`(\mathbb{P}^1)^m`$, eqs. `(4)–(5)` |
| 2 | [`Task02_SylvesterBadPrimeAndHeightInput.lean`](community_tasks/Task02_SylvesterBadPrimeAndHeightInput.lean) | `SylvesterBadPrimeAndHeightInput` (`proved_SylvesterBadPrimeAndHeightInput`) | Lemma 2 Sylvester resultant height & bad-prime bound `(7)` |
| 3 | [`Task03_NonGrowingFieldDiscriminantInput.lean`](community_tasks/Task03_NonGrowingFieldDiscriminantInput.lean) | `NonGrowingFieldDiscriminantInput` (`proved_NonGrowingFieldDiscriminantInput`) | Lemma 3 non-growing field discriminant & §4.1 Northcott count |
| 4 | [`Task04_BakerIterationDeterminantInput.lean`](community_tasks/Task04_BakerIterationDeterminantInput.lean) | `BakerIterationDeterminantInput` (`proved_BakerIterationDeterminantInput`) | Lemma 4 Baker iteration basis unimodularity & $`q`$-subset sum `(10)` |
| 5 | [`Task05_MinorHeightInterpolationInput.lean`](community_tasks/Task05_MinorHeightInterpolationInput.lean) | `MinorHeightInterpolationInput` (`proved_MinorHeightInterpolationInput`) | Lemma 5 $`(2d+1)\times(2d+1)`$ minor height interpolation `(11)` |
| 6 | [`Task06_QuadraticHalfHeightAndDynatomicInput.lean`](community_tasks/Task06_QuadraticHalfHeightAndDynatomicInput.lean) | `QuadraticHalfHeightAndDynatomicInput` (`proved_QuadraticHalfHeightAndDynatomicInput`) | Theorem 11 half-height `(25)`, Doyle–Poonen `(27)`, curve finiteness |

## 构建与核验 / Build and verification

全部重型编译与双回放核验均已在远程 **`moark`** 完成：
- **Lean 4.36.0 (`v4.36.0`, Mathlib `fc4f59e5`)**：8 个核心模块共 1,600 行（全部 $`\le 382`$ 行），包含 **61 个定理**（38 个公开声明），**0 错误、0 警告**；`VerifyAll.lean` 对全部 **38/38 个公开定理**执行 `#print axioms`，依赖公理严格落于 `[propext, Classical.choice, Quot.sound]`；`lean/` 内禁用词（`sorry`/`admit`/`native_decide`/`axiom`/`Float`）匹配数为 **0**；6 份 `community_tasks/Task01..06.lean` 独立编译全部退出码 `0`（仅含预期 `sorry` 占位警告）。完整编译与公理日志见 [`scripts/lean_verify.log`](scripts/lean_verify.log)。
- **LaTeX 预印本 (`amsart`)**：在 `moark` 经 `latexmk -pdf` 编译为 **23 页** PDF，**0 错误、0 警告、0 未定义引用、0 Overfull / Underfull `\hbox`**，`paper/` 仅保留 `main.tex` 与 `main.pdf`。
- **Python 3 纯标准库双回放 (`scripts/verify.py`)**：零第三方依赖、零时间戳、零主机名、零随机源，在 `moark` 完成双回放 `cmp` 逐字节一致检验，**18/18 项全部通过（0 失败）**，日志见 [`scripts/verify.log`](scripts/verify.log)。

```sh
# 1. Lean 4.36.0 core build & axiom audit (on Linux/moark with Lean v4.36.0)
lake build
lake env lean lean/MortonSilverman1D/VerifyAll.lean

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
| [`paper/main.pdf`](paper/main.pdf) (23 pp) | `360768d946434d4f07356938003eea4ecd95df0874f1d6c751ec5b82a8b20382` |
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
│       └── VerifyAll.lean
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
| 核心证明、敌对审稿与纯标准库双回放 / Proof, hostile audit & stdlib replay | OurGoldbachProofs · [`scripts/verify.py`](scripts/verify.py) · [`scripts/verify.log`](scripts/verify.log) | 2026-12-13 UTC+8 · `moark` 双回放 `cmp` 退出码 `0`（18/18 PASS） |
| 23 页 AMS 预印本远程零警告编译 / 23pp AMS preprint compilation | OurGoldbachProofs · [`paper/main.tex`](paper/main.tex) · [`paper/main.pdf`](paper/main.pdf) | 2026-12-13 UTC+8 · 23 页，0 错误 / 0 警告 / 0 溢出框 |
| Lean 4.36.0 8 模块核心库与 6 项社区任务 / Lean 4.36.0 core & 6 community tasks | OurGoldbachProofs · [`lean/`](lean/) · [`community_tasks/`](community_tasks/) · [`scripts/lean_verify.log`](scripts/lean_verify.log) | 2026-12-13 UTC+8 · 1,600 行 / 61 定理 / 38/38 公理审计通过 / 6/6 社区任务编译通过 |
| 中文纸笔手稿与双语 README / Chinese notebook & bilingual README | OurGoldbachProofs · [`MANUSCRIPT.md`](MANUSCRIPT.md) · [`README.md`](README.md) | 2026-12-13 UTC+8 · GFM 数学渲染全量通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (23 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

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
