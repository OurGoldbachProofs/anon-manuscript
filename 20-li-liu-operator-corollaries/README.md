# Li–Liu 算子推论与四大旗舰主定理 / Flagship Arithmetic Theorems and Corollaries on the Li–Liu Operator

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 未经同行评议 / Unreviewed preprint · P+L（Lean 4.36.0 三库联合形式化：48 文件 / 358 条源码定理 / 9 项接口全消解 / 三库全量六内核通过 / Unified three-library Lean 4.36.0 formalization: 48 files, 358 source theorems, 9 discharged interfaces, 6-kernel verified）**

[英文论文 / PDF · 76 pp.](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文推导 / Chinese notebook](MANUSCRIPT.md) · [四大旗舰核验 / Flagship checks](scripts/verify_flagships.py) · [基础算子核验 / Operator Part V checks](scripts/verify.py) · [推论卷核验 / Operator Parts VI–IX checks](scripts/verify_parts2to5.py) · [Lean 4.36.0 三库入口 / Lean libraries](lean/) · [社区任务 / Community tasks](community_tasks/MANIFEST.md)

本 76 页、九部、36 节专著（*Short Twists and Prime Correlations*）在开篇第一至四部（`§§2–17`）集中呈现四项独立的旗舰主定理（**旗舰定理 A–D**），随后在第五至九部（`§§18–36`）收拢精炼后的 Li–Liu 算子五部推论体系。四项旗舰定理分别确立：（A）面向**全部**具有完全有理 2-扭与任意个数 $`k \ge 0`$ 奇 $`I^*_{4j+2}`$ 坏位椭圆曲线的短**素数扭**同时秩 $`0/1`$ 与 $`\mathrm{Ш}[2] = 0`$ 定理（下探至 $`X \ge C\,4^m\log^4(2NX)`$，含任意固定 $`X \ge N^\eta`$）；（B）面向**全体** $`E/\mathbb{Q}`$ 的亚 $`\sqrt{N}`$ 短**无平方因子扭**突破 $`X \ge N^{83791/200000} = N^{0.418955}`$（含精确全次数无符号壁垒 $`1/\sqrt{6}`$、导子双边锐界、分离全二扭矩 $`M_0, M_1`$ 及一般单有理 2-扭精确比例**素数扭**充要判据）；（C）面向**全体固定素数幂** $`q \ge 3`$（含 $`q = 3, 4`$）的移位条带 $`1/3 < a < 1/2`$ 无条件密一全空间函数域假设 S（任意多项式例外集 $`O(q^d d^{-B})`$、允许非无平方移位 $`h`$，并给出 Du–Shen–Wang `2612.03481v1` 定理 6.1(1) 全参数版本的单素与全支撑显式反例）；以及（D）经审计的 $`19/8`$ 四次矩与锐利移动窗转移给出的整数中央零点密度 $`X^{9/8+\varepsilon}`$、密一无零区 $`\beta < 5/8`$、$`L^{-1+o(1)}`$ 双腿迹替换与精确 $`1/2`$ 阶带号 Fredholm 行列式 $`\cos x\sinh(x)/x`$。核心结构证明已由 Lean 4.36.0 三库联合形式化（`UniversalTwoTorsion`、`CentralZeroDensity`、`LiLiuOperatorCorollaries`，共 **48 文件 / 7,185 行 / 358 条源码定理 / 440 条内核定理常量**，9 项代数/调和分析/归约接口全部消解，含零输入无条件 `universalBinary_closed`、无条件对偶大筛 `Sampling 16` 与全部 6 项第五部解析归约，仅余 1 道 480 分 GRH 解析社区任务）。

This 76-page, 9-part, 36-section monograph (*Short Twists and Prime Correlations*) opens in Parts I–IV (`§§2–17`) with four standalone **Flagship Main Theorems (Theorems A–D)** before presenting the streamlined five-part suite of Li–Liu operator corollaries in Parts V–IX (`§§18–36`). The four flagship theorems establish: **(A)** arbitrary-$`k`$ universal short **prime twists** ($`d = \sigma_r q`$, $`q \nmid 2N`$) with simultaneous $`r_d \in \{0, 1\}`$ and $`\mathrm{Ш}(E^{(d)})[2] = 0`$ down to $`X \ge C\,4^m\log^4(2NX)`$ (including $`X \ge N^\eta`$ for every fixed $`\eta > 0`$) for every $`E/\mathbb{Q}`$ with full rational 2-torsion; **(B)** sub-$`\sqrt{N}`$ short **squarefree twists** for **all** $`E/\mathbb{Q}`$ reaching $`X \ge N^{83791/200000} = N^{0.418955}`$ ($`< 3/7 < 7/16`$), explicit positive proportions at $`N^{3/4}`$, $`N^{2/3}`$, and $`N^{1/2}`$, the exact all-degree unsigned wall $`1/\sqrt{6}`$, sharp two-sided conductor bounds for $`S_d R_d`$, separated full-2-torsion moments $`M_0, M_1`$, and a necessary-and-sufficient exact-proportion **prime-twist** criterion for general single rational 2-torsion; **(C)** unconditional density-1 full-space shifted-strip Hypothesis S on $`1/3 < a < 1/2`$ for **every fixed** $`q \ge 3`$ (including $`q = 3, 4`$) with arbitrary polynomial exceptional set $`O(q^d d^{-B})`$ and non-squarefree shifts $`h`$ allowed, plus fixed-$`q = 3`$ shifted-coset bounds, pointwise full-space thresholds, and an explicit counterexample to the full-parameter statement of Du–Shen–Wang (`2612.03481v1`, Theorem 6.1(1)); and **(D)** integer central zero-density $`X^{9/8+\varepsilon}`$ with density-1 zero-free strip $`\beta < 5/8`$, averaged twin saving $`X^{3/8+\varepsilon}/H`$, $`L^{-1+o(1)}`$ double-leg trace replacement, and the exact order-$`1/2`$ signed Fredholm determinant $`\cos x\sinh(x)/x`$. Core proofs are formalized in Lean 4.36.0 across three libraries (**48 files / 7,185 lines / 358 source theorems / 440 kernel constants**), with **all 9 algebraic, harmonic, and reduction interfaces discharged** (`universalBinary_closed` with zero inputs, `Sampling 16`, and all 6 Part V analytic-input reductions), leaving only **1** open 480-point GRH analytic community task.

## 四大旗舰主定理 / Four Flagship Main Theorems

| 旗舰与位置 / Flagship & Location | 问题与精确参数族 / Problem & Parameter Family | 核心定量结果 / Headline Quantitative Result | 核验状态 / Verification |
| --- | --- | --- | --- |
| **旗舰定理 A / Flagship A** (Part I, §§2–3, Thm. 3.1) | 全部完全有理 2-扭 $`E/\mathbb{Q}`$，任意 $`k \ge 0`$ 奇 $`I^*_{4j+2}`$ 坏位，**素数扭** $`d = \sigma_r q`$（$`q \nmid 2N`$） / Every full-2-torsion $`E/\mathbb{Q}`$, arbitrary $`k \ge 0`$ odd $`I^*_{4j+2}`$ places, **prime twists** $`d = \sigma_r q`$ ($`q \nmid 2N`$) | 在 $`X \ge C\,4^m\log^4(2NX)`$（含任意固定 $`X \ge N^\eta`$）内同时给出 $`\gg X/(2^m\log X)`$ 个素数扭满足 $`r_d \in \{0, 1\}`$ 与 $`\mathrm{Ш}(E^{(d)})[2] = 0`$ / Simultaneous $`r_d \in \{0,1\}`$ and $`\mathrm{Ш}[2] = 0`$ for $`\gg X/(2^m\log X)`$ primes in $`(X, 2X]`$ down to $`X \ge C\,4^m\log^4(2NX)`$ (incl. $`X \ge N^\eta`$) | Paper + Exact Python + **Lean 4.36.0 (`UniversalTwoTorsion`, 30 files / 189 thms, zero-input `universalBinary_closed`)** |
| **旗舰定理 B / Flagship B** (Part II, §§4–9, Thms. 6.1, 7.2, 8.1, 9.1) | **全体** $`E/\mathbb{Q}`$ 的**无平方因子扭**（$`d`$ 无平方，$`(d, 2N) = 1`$，双号 $`\pm d`$）与一般单有理 2-扭**素数扭** / **Squarefree twists** ($`(d,2N)=1`$, double-signed) for **all** $`E/\mathbb{Q}`$, plus single-2-torsion **prime-twist** criterion | 破 $`\sqrt{N}`$ 至 $`X \ge N^{83791/200000} = N^{0.418955}`$（$`< 3/7 < 7/16`$）；比例 $`0.166691`$（$`N^{3/4}`$）、$`0.125603`$（$`N^{2/3}`$）、$`0.01408`$（$`N^{1/2}`$）；精确无符号壁垒 $`1/\sqrt{6}`$；导子双边锐界 $`N^{1/12-\varepsilon} \cdots N^{1/2+\varepsilon}`$；分离 $`M_0, M_1`$；单二扭素数扭充要判据（$`q=17`$ 通过 vs $`q=41`$ 失败） / Sub-$`\sqrt{N}`$ reach $`N^{0.418955}`$; proportions $`0.166691`$, $`0.125603`$, $`0.01408`$; exact wall $`1/\sqrt{6}`$; sharp conductor bounds $`N^{1/12-\varepsilon}\cdots N^{1/2+\varepsilon}`$; separated $`M_0,M_1`$; single-2-torsion prime criterion ($`q=17`$ vs $`q=41`$) | Paper + Exact Python + **Lean 4.36.0 (`Certificate`, `Proportions`, `Hermite`, `Transfer`)** |
| **旗舰定理 C / Flagship C** (Part III, §§10–13, Thm. 11.2) | **全体固定** $`q \ge 3`$（含 $`q = 3, 4`$）多项式环 $`\mathbb{F}_q[T]`$，移位条带 $`1/3 < a < 1/2`$，允许非无平方 $`h`$ / **Every fixed** $`q \ge 3`$ (incl. $`q=3,4`$) over $`\mathbb{F}_q[T]`$, shifted strip $`1/3 < a < 1/2`$, non-squarefree $`h`$ allowed | 无条件密一全空间假设 S，任意多项式例外集 $`O(q^d d^{-B})`$；固定 $`q=3`$ 等差移位陪集 $`3^{(1/6+\varepsilon)d}`$；逐点全空间阈值奇 $`213{,}000`$ / 无平方 $`64{,}000`$；Du–Shen–Wang `2612.03481v1` 定理 6.1(1) 单素与全支撑反例 / Unconditional density-1 full-space Hypothesis S ($`O(q^d d^{-B})`$ exceptions); $`q=3`$ shifted coset $`3^{(1/6+\varepsilon)d}`$; pointwise thresholds odd $`213{,}000`$ / sqfree $`64{,}000`$; explicit DSW `2612.03481v1` Thm. 6.1(1) counterexample | Paper + Exact Python (108 finite-degree moment rows & exact 4th-moment refutations) |
| **旗舰定理 D / Flagship D** (Part IV, §§14–17, Thm. 16.1) | 整数 Li–Liu 中央算子、$`19/8`$ 四次矩转移与带号 Fredholm 行列式 / Integer central Li–Liu operator, $`19/8`$ fourth-moment transfer & signed Fredholm determinant | 中央零点密度 $`X^{9/8+\varepsilon}`$、密一无零区 $`\beta < 5/8`$、平均孪生界 $`X^{3/8+\varepsilon}/H`$、$`L^{-1+o(1)}`$ 双腿迹替换与精确 $`1/2`$ 阶行列式 $`\cos x\sinh(x)/x`$（$`x = \sqrt{Sz}/6`$） / Central zero-density $`X^{9/8+\varepsilon}`$, density-1 zero-free strip $`\beta < 5/8`$, averaged twin $`X^{3/8+\varepsilon}/H`$, $`L^{-1+o(1)}`$ double-leg trace replacement & exact det $`\cos x\sinh(x)/x`$ ($`x = \sqrt{Sz}/6`$) | Paper + Exact Python + **Lean 4.36.0 (`CentralZeroDensity`, 7 files / 65 thms, discharged `Sampling 16`)** |

### 旗舰定理 A（Part I, §§2–3, Theorem 3.1）：任意 $`k`$ 普适全二扭短素数扭 / Flagship Theorem A: Arbitrary-$`k`$ Universal Full-2-Torsion Short Prime Twists

设 $`E/\mathbb{Q}`$ 为导子 $`N`$ 的椭圆曲线且具有完全有理 2-扭 $`E(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2`$，允许**任意**个数 $`k \ge 0`$ 的奇 $`I^*_{4j+2}`$ 加性坏位；记 $`m`$ 为整除 $`N`$ 的奇素数个数。存在单个有限局部类（指定模 8 奇余类及 $`N`$ 的每个奇素因子处的单位平方类）与两个相反符号 $`\sigma_0, \sigma_1 \in \{\pm 1\}`$，使得该类中每个满足 $`q \nmid 2N`$ 的**素数扭** $`d = \sigma_r q`$ 均满足

```math
\dim_{\mathbb{F}_2}\mathrm{Sel}_2(E^{(d)}) = 2 + r,
\qquad
r_d = \mathrm{ord}_{s=1}L(E^{(d)}, s) = r,
\qquad
\mathrm{Ш}(E^{(d)})[2] = 0.
```

对绝对常数 $`C`$ 与所有

```math
X \ge C\,4^m\log^4(2NX)
\qquad
\bigl(\text{in particular, sufficiently large } X \ge N^\eta \text{ for every fixed } \eta > 0\bigr),
```

两种符号在 $`(X, 2X]`$ 中各自给出 $`\gg X/(2^m\log X)`$ 个上述素数扭。证明结合二进 135 个完整拉格朗日子空间分类、特征 2 边界 Schur 补归约与无限制 $`k`$ 的二元下降，配已证 Dirichlet GRH、Dedekind ERH 与精确低余秩 BSD。核心二元图下降定理已由 Lean 4.36.0 库 [`UniversalTwoTorsion`](lean/UniversalTwoTorsion.lean) 完整闭合（30 文件 / 3,799 行 / 189 条源码定理；`UniformFourier` 与 `UniformPointCount` 均已完全消解，零输入无条件导出 `universalBinary_unconditional` 与 `universalBinary_closed`）。

For **every** elliptic curve $`E/\mathbb{Q}`$ of conductor $`N`$ ($`m`$ odd prime divisors) with full rational 2-torsion $`E(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2`$ and **arbitrary** number $`k \ge 0`$ of odd $`I^*_{4j+2}`$ places, one finite local class and two opposite signs $`\sigma_0, \sigma_1`$ ensure that every **prime twist** $`d = \sigma_r q`$ ($`q \nmid 2N`$) in the class satisfies $`\dim_{\mathbb{F}_2}\mathrm{Sel}_2(E^{(d)}) = 2 + r`$, $`r_d = r \in \{0, 1\}`$, and $`\mathrm{Ш}(E^{(d)})[2] = 0`$, yielding $`\gg X/(2^m\log X)`$ primes in $`(X, 2X]`$ for each sign whenever $`X \ge C\,4^m\log^4(2NX)`$ (in particular for $`X \ge N^\eta`$ for every fixed $`\eta > 0`$). The entire characteristic-2 Lagrangian catalogue, Schur reduction, Fourier expansion (`uniformFourier_proved`), and uniform point count (`uniformPointCount_proved`) are formalized in [`UniversalTwoTorsion`](lean/UniversalTwoTorsion.lean) (30 files / 189 source theorems), closing `universalBinary_unconditional` and `universalBinary_closed` with zero unproved inputs.

### 旗舰定理 B（Part II, §§4–9, Theorems 6.1, 7.2, 8.1, 9.1）：全体椭圆曲线亚 $`\sqrt{N}`$ 短无平方因子扭与单二扭素数扭判据 / Flagship Theorem B: Sub-$`\sqrt{N}`$ Short Squarefree Twists for All $`E/\mathbb{Q}`$ & Single-2-Torsion Prime-Twist Criterion

本定理严格区分**无平方因子扭**与**素数扭**两类参数族：

1. **全体 $`E/\mathbb{Q}`$ 的亚 $`\sqrt{N}`$ 无平方因子扭（Theorem 6.1，无任何有理扭点限制）**：取无平方因子、双号且满足 $`(d, 2N) = 1`$ 的二次扭 $`d`$（记 $`Q = NX^2`$，$`L = \log Q`$，$`F_d(s) = L(E^{(d)}, s + 1/2)`$），通过连续无穷次 Poisson 积分测试与 14 项精确有理核证书击穿 $`N^{1/2}`$、$`N^{7/16}`$ 与 $`N^{3/7}`$ 壁垒，对所有

```math
X \ge N^{83791/200000} = N^{0.418955}
\qquad
\Bigl(\frac{83791}{200000} < \frac{3}{7} < \frac{7}{16} < \frac{1}{2}\Bigr)
```

一致地保证正比例无平方因子扭满足 $`r_d = \mathrm{ord}_{1/2} F_d \in \{0, 1\}`$ 与 $`F_d^{(r_d)}(1/2) = L^{r_d - 1/2 + o(1)}`$，并在经典窗口给出显式比例下界：$`X \ge N^{3/4}`$ 处 $`0.166691`$、$`X \ge N^{2/3}`$ 处 $`0.125603`$、$`X \ge N^{1/2}`$ 处 $`0.01408`$（$`44/3125`$）。同时确立：
   - **精确全次数无符号壁垒 $`1/\sqrt{6}`$**（配 1–3 次多项式空间 Loewner 区间包络与连续一度 Fredholm 谱下界）；
   - **导子双边锐界（Theorem 7.2）**：除去相对测度 $`o(1)`$ 的例外集后，记 $`S_d = \lvert\mathrm{Ш}(E^{(d)})\rvert`$ 与调节子 $`R_d`$（秩零时 $`R_d = 1`$），在正比例子集上满足

```math
N^{1/12-\varepsilon}\sqrt{X}\,L^{r_d-1/2-\delta_E-o(1)}
\ll_{\varepsilon} S_d R_d \ll_{\varepsilon}
N^{1/2+\varepsilon}\sqrt{X}\,L^{r_d-1/2-\delta_E+o(1)},
```

且两个导子幂次 $`1/12`$ 与 $`1/2`$ 均在 $`N^{o(1)}`$ 误差内达到；
   - **分离的全二扭一阶矩（Theorem 8.1）**：对具有完全有理 2-扭的曲线分别界定 $`M_0`$ 与 $`M_1`$。
2. **一般单有理 2-扭的素数扭充要判据（Theorem 9.1）**：对仅有一个有理 2-扭点的曲线经二次域下降建立**素数扭**精确比例的充要判据，例如在 $`E : y^2 = x^3 + 4x`$ 上精确区分 $`q = 17`$（通过，减去有理扭后 Selmer 维数为 $`0`$）与 $`q = 41`$（失败，Selmer 维数为 $`2`$）。

核心有理盈余证书（`exactSurplus`、`threshold`）、三大窗口比例（`proportions`、`half`）、Hermite 装填（`hermitePacking`）与迹转移恒等式（`traceTransfer`、`supportFloor`）均已纳入 Lean 4.36.0 零公理形式化。

This theorem explicitly separates **squarefree twists** from **prime twists**: (1) for **every** elliptic curve $`E/\mathbb{Q}`$ (no torsion assumption), double-signed **squarefree** parameters $`d`$ with $`(d, 2N) = 1`$ reach below $`\sqrt{N}`$, $`N^{7/16}`$, and $`N^{3/7}`$ down to $`X \ge N^{83791/200000} = N^{0.418955}`$ (Theorem 6.1), with explicit combined proportions $`\ge 0.166691`$ ($`X \ge N^{3/4}`$), $`\ge 0.125603`$ ($`X \ge N^{2/3}`$), and $`\ge 0.01408`$ ($`44/3125`$, $`X \ge N^{1/2}`$), alongside the exact all-degree unsigned wall $`1/\sqrt{6}`$, sharp two-sided conductor bounds $`N^{1/12-\varepsilon}\sqrt{X}\,L^{r_d-1/2-\delta_E-o(1)} \ll_\varepsilon S_d R_d \ll_\varepsilon N^{1/2+\varepsilon}\sqrt{X}\,L^{r_d-1/2-\delta_E+o(1)}`$ (Theorem 7.2), and separated full-2-torsion first moments $`M_0, M_1`$ (Theorem 8.1); (2) for curves with a single rational 2-torsion point, Theorem 9.1 gives a necessary-and-sufficient exact-proportion **prime-twist** criterion separating passing ($`q = 17`$) from failing ($`q = 41`$) primes on $`y^2 = x^3 + 4x`$. The exact rational surplus, proportion inequalities, Hermite packing, and trace-transfer identities are formalized in Lean 4.36.0 (`UniversalTwoTorsion.{Certificate,Proportions,Hermite,Transfer}`).

### 旗舰定理 C（Part III, §§10–13, Theorem 11.2）：全体固定 $`q \ge 3`$（含 $`q = 3, 4`$）移位条带密一全空间假设 S 与 DSW 反例 / Flagship Theorem C: Unconditional Density-1 Full-Space Shifted-Strip Hypothesis S for Every Fixed $`q \ge 3$` (incl. $`q = 3, 4`$) & DSW Counterexample

对**任意固定素数幂** $`q \ge 3`$（明确包含特征 3 的 $`q = 3`$ 与特征 2 的 $`q = 4`$）、任意移位条带横坐标 $`1/3 < a < 1/2`$ 及任意 $`\varepsilon, B > 0`$，无条件证得多项式环 $`\mathbb{F}_q[T]`$ 上保留全部模态的全空间移位矩阵 $`A`$ 满足

```math
\bigl(\mathbb{E}_{h \in \mathcal{M}_d}\lVert A\rVert_1^2\bigr)^{1/2}
\ll_{q, a, \varepsilon} d^{1 - 3a + \varepsilon},
\qquad
\#\bigl\{h \in \mathcal{M}_d : \lVert A\rVert_1 > d^{1 - 3a + \varepsilon}\bigr\}
\ll_{q, a, \varepsilon, B} q^d d^{-B}.
```

从而在任意固定域 $`\mathbb{F}_q`$（$`q \ge 3`$，含 $`q = 3, 4`$）上无条件成立密一全空间假设 S。证明以行列式格优先分块组织 Hughes 行列式矩，明确**允许非无平方移位 $`h`$**（并在 $`q = 3, 4`$ 上逐项校验全部 108 行 `all`/`sf`/`rep`/`irr` 精确有限次矩表，含 $`n = 0`$ 与 $`m = n = d`$）。同时给出：

- 在原始权下对固定 $`q = 3`$，每个等差陪集 $`h_0 + D V_j`$（$`h_0 \in \mathcal{M}_d`$，$`D \neq 0`$，$`\deg D + j \le d`$，$`j \le d/3`$）上的例外模数至多为 $`3^{(1/6+\varepsilon)d}`$；
- 对 $`1/8 \le a < 1/2`$，全空间移位估计在奇域 $`q \ge 213{,}000`$ 对全部模数（以及 $`q \ge 64{,}000`$ 对无平方模数）逐点指数衰减；
- 对 Du–Shen–Wang（`arXiv:2612.03481v1`）定理 6.1(1) 全参数陈述的**显式单素与全支撑反例**：在 $`q = 3, s = 2, r = 12, n = 16`$ 处精确四次矩等于 $`77272721191846/22876792454961 > 1`$，在 $`s = 1`$ 处 $`\{T, T+1, T+2\}`$ 上全部四类等价全支撑符号向量均严格超过 $`1`$。

For **every fixed prime power** $`q \ge 3`$ (including $`q = 3`$ and $`q = 4`$), every shifted-strip abscissa $`1/3 < a < 1/2`$, and every $`\varepsilon, B > 0`$, Theorem 11.2 proves unconditionally that $`(\mathbb{E}_{h \in \mathcal{M}_d}\lVert A\rVert_1^2)^{1/2} \ll_{q, a, \varepsilon} d^{1-3a+\varepsilon}`$ and that the same bound for $`\lVert A\rVert_1`$ holds outside $`O_{q, a, \varepsilon, B}(q^d d^{-B})`$ moduli—establishing unconditional density-1 full-space Hypothesis S over $`\mathbb{F}_q[T]`$. Determinant-lattice-first Hughes determinant blocks remove squarefree restrictions on $`h`$ (checked across 108 exact finite-degree rows for $`q = 3, 4`$). Companion results establish a fixed-$`q = 3`$ shifted-coset bound $`3^{(1/6+\varepsilon)d}`$ on progressions $`h_0 + D V_j`$, pointwise exponential full-space thresholds at odd $`q \ge 213{,}000`$ and squarefree $`q \ge 64{,}000`$, and an explicit single-prime and full-support counterexample refuting the full-parameter reflection moment of Du–Shen–Wang (`2612.03481v1`, Theorem 6.1(1)).

### 旗舰定理 D（Part IV, §§14–17, Theorem 16.1）：整数中央零点密度 $`X^{9/8+\varepsilon}`$ / $`\beta < 5/8`$、双腿迹替换与精确 $`1/2`$ 阶带号 Fredholm 行列式 / Flagship Theorem D: Integer Central Zero-Density $`X^{9/8+\varepsilon}`$ / $`\beta < 5/8`$, Double-Leg Trace Replacement & Exact Order-$`1/2`$ Signed Fredholm Determinant

对偶数 $`N \in [X, 2X]`$，令 $`B`$ 为中心区间 $`I = (1/3, 2/3)`$ 上由反射测度 $`S\,du - \nu_N`$ 诱导的算子，$`D_B(z) = \det(1 - z B)`$ 为其带号 Fredholm 行列式，$`n_N(\sigma)`$ 计 $`\mathcal{X}_N(q) = D_B(z)D_B(-z)`$（$`z^2 = 4\kappa^2 q(1-q)/\delta_N^2`$）在 $`\Re q > \sigma`$ 的零点重数。审计 Zhou 等人（`arXiv:2612.01454v1`）的 $`19/8`$ 四次矩引擎（五组图谱与线性松弛证明 $`u + 2v \ge 1/4`$，对应增益 $`\theta = 5/8`$）并结合锐利移动区间 Dirichlet 核转移，证得 $`D_B`$ 阶数为 $`1/2`$ 且对任意 $`\varepsilon > 0`$：

```math
\mathbb{E}_N\lVert B\rVert_1^2 \ll_{\varepsilon} X^{-5/8+\varepsilon},
\qquad
\sum_{N \in [X, 2X]} n_N(1/2) \ll_{\varepsilon} X^{9/8+\varepsilon},
```

并且对每个固定 $`0 \le \beta < 5/8`$，区域 $`\Re q \ge 1 - X^{-1+\beta}`$ 在除 $`o(X)`$ 个偶数之外全部无零点；对素数差 $`2h`$（$`1 \le h \le H \le X/4`$），平均迹范数均方为 $`O_\varepsilon(X^{3/8+\varepsilon}/H)`$（在全部 $`H > X^{3/4}`$ 区间严格优于 $`3/5`$ 转移）。同时确立：

- 在导数范数下，连续模型单独给出**精确 $`1/2`$ 阶带号 Fredholm 行列式** $`\cos x\,\sinh(x)/x`$（其中 $`x = \sqrt{S z}/6`$）；在 Hardy 范数下，对 $`N \ge 10^6`$ 两次虚轴求值即可精确恢复中央有序素数对计数；
- 用奇偶受限 Selberg 权同时替换双侧素数示性函数，在每个固定偶数处的迹范数代价仅为 $`L^{-1+o(1)}`$（由无平方奇素因子半截 Möbius 消去恒等式 `half_cut` 驱动）。

上述核心推理链——包含 `Engine`（`three_eighths_rank`）、`Window`（`moving_window`）、`Density`（`nine_eighths`、`twin_crossover`、`window_to_nine_eighths`）、`Algebra`（`half_cut`、`block_det`）、`Inputs`（`weighted_fourth`）以及**已无条件消解的对偶 Fourier 大筛 `Sampling 16`**——已由 Lean 4.36.0 库 [`CentralZeroDensity`](lean/CentralZeroDensity.lean) 形式化（7 文件 / 1,130 行 / 65 条源码定理）。

Auditing the Zhou et al. (`2612.01454v1`) $`19/8`$ fourth-moment engine ($`u + 2v \ge 1/4`$, gain $`\theta = 5/8`$) and coupling it with a sharp moving-interval Dirichlet-kernel transfer proves in Theorem 16.1 that $`D_B(z) = \det(1 - z B)`$ has order $`1/2`$, $`\mathbb{E}_N\lVert B\rVert_1^2 \ll_\varepsilon X^{-5/8+\varepsilon}`$, $`\sum_N n_N(1/2) \ll_\varepsilon X^{9/8+\varepsilon}`$, and for each fixed $`0 \le \beta < 5/8`$ the region $`\Re q \ge 1 - X^{-1+\beta}`$ is zero-free for all but $`o(X)`$ even targets; for prime differences $`2h`$ ($`1 \le h \le H \le X/4`$), the mean square trace norm is $`O_\varepsilon(X^{3/8+\varepsilon}/H)`$. In the derivative norm the continuous model has exact determinant $`\cos x\,\sinh(x)/x`$ with $`x = \sqrt{Sz}/6`$, and replacing both prime indicators by parity-restricted Selberg weights costs $`L^{-1+o(1)}`$ in trace norm at every even target. The entire algebraic, spectral, window-transfer, and dual Fourier large-sieve core—including the unconditionally discharged `Sampling 16` theorem—is formalized in [`CentralZeroDensity`](lean/CentralZeroDensity.lean) (7 files / 65 source theorems).

## 主要结果 / Main results

除开篇第一至四部的四项旗舰主定理（**旗舰定理 A–D**）外，专著在第五至九部（`§§18–36`）完整保留并精炼了五部 Li–Liu 算子推论体系。记 $`L = \log N`$，$`\ell = \log L`$，$`S = \mathfrak S(N)`$ 为 Goldbach 奇异级数，$`\mathcal Q = \lVert v_{\phi,W}\rVert^2`$。基础算子部分（Part V）在移位条带 $`a = 1/2 - 1/(4\ell)`$ 与中央压缩上给出：

Beyond Flagship Theorems A–D (Parts I–IV), Parts V–IX (`§§18–36`) retain the streamlined five-part Li–Liu operator corollaries. With $`S = \mathfrak S(N)`$, $`L = \log N`$, and $`\ell = \log L`$, Part V establishes the shifted-strip full-space bound and central-compression trace bound:

```math
\mathcal Q\lVert T_{N,W}\rVert \ll_{\phi,m} S\ell,
\qquad
\lVert CT_N C\rVert_1 \ll S.
```

| 卷部与章节 / Part & Sections | 核心结论 / Core Results | 核验 / Verification |
| --- | --- | --- |
| **Parts I–IV · 旗舰定理 A–D** (`§§2–17`, Thms. 3.1, 6.1, 7.2, 8.1, 9.1, 11.2, 16.1) | 任意 $`k`$ 全二扭短素数扭（$`X \ge C\,4^m\log^4(2NX)`$）；全 $`E/\mathbb{Q}`$ 亚 $`\sqrt{N}`$ 无平方因子扭至 $`N^{0.418955}`$、壁垒 $`1/\sqrt{6}`$、导子双边锐界与单二扭素数扭判据；全体固定 $`q \ge 3`$ 移带密一全空间假设 S 与 DSW 反例；整数中央零点密度 $`X^{9/8+\varepsilon}`$ / $`\beta < 5/8`$、$`L^{-1+o(1)}`$ 迹替换与 $`\cos x\sinh(x)/x`$ 行列式 / Universal full-2-torsion short prime twists; sub-$`\sqrt{N}`$ squarefree twists to $`N^{0.418955}`$, wall $`1/\sqrt{6}`$, sharp conductor bounds & single-2-torsion prime criterion; fixed-$`q \ge 3`$ density-1 full-space Hypothesis S & DSW counterexample; central zero-density $`X^{9/8+\varepsilon}`$ / $`\beta < 5/8`$, trace replacement & exact det $`\cos x\sinh(x)/x`$. | Paper + Exact Python (`verify_flagships.py`) + **Lean 4.36.0 (`UniversalTwoTorsion` 189 thms & `CentralZeroDensity` 65 thms)** |
| **Part V · 算子推论（移带与中央谱）** (`§§18–23`) | 移带去对角压至 $`O_{\phi,m}(S\ell)`$（谱积宽度提高 $`L^4/(S^2\ell^2)`$ 倍）；双模相减 $`T_N^{\mathrm{2cond}} = T_N - T_{2N}^{[N]}`$ 彻底消去算术对角（平均导子差 $`2\log 2`$）；Beta 算子单射迹类及锐利 Schatten 阶 $`(L, L^{3/2}, L^2)`$ 与 $`(S, \sqrt L, L)`$；中央压缩 $`\lVert C T_N C\rVert_1 \ll S`$ 与锐利差异迹转移 $`O(d(1+\log(V/d)))`$；$`Y = N^{1/3}`$ 短除数剥离至迹误差 $`O_\delta(N^{-1/6+\delta})`$；法向微分 $`\mathcal E = 1+u\partial_u+v\partial_v`$ 单侧截断零点判据与 $`N = 2^k`$ 裸零点差反例 / Shifted-strip $`O_{\phi,m}(S\ell)`$; diagonal-free $`T_N^{\mathrm{2cond}}`$; sharp Beta spectra; central compression $`O(S)`$ & discrepancy transfer; $`Y=N^{1/3}`$ peeling; normal-derivative truncated-zero criterion & $`N=2^k`$ counterexample. | Paper + Exact Python (`verify.py`) + **Lean 4.36.0 (`LiLiuOperatorCorollaries`, 11 files / 104 thms, 6/6 reductions discharged)** |
| **Part VI · 比值与谱异常值** (`§§24–26`) | 两类比值模型算子 Hilbert–Schmidt 差无条件 $`O_\varepsilon(N^{-1+\varepsilon})`$；Gou–Wang–Xu 比值猜想推出加法奇偶、生长窗 $`N(\log N)^c`$（$`c < 1`$）控制与 $`\lVert T_N\rVert_2 = o(\log^2 N)`$；Yilin Liu 反例与三簇合成谱界定速率障碍 / Unconditional $`O_\varepsilon(N^{-1+\varepsilon})`$ HS model comparison; conditional GWX ratios consequences; real and synthetic spectral obstructions. | Paper + Exact Python (`verify_parts2to5.py`) |
| **Part VII · 一阶矩与素数窗** (`§§27–29`) | 奇特征免对角一阶矩与删素数有限修正、随机/扩模确定性截断；四个 Landau 问题与 $`2^n`$ 塔的 Hardy 空间实现；Legendre 单侧筛归结至 $`[0.87, 1]`$ 短因子精确有理比较（下界 $`> 0.014018301`$） / Diagonal-free odd first moment with prime-deletion correction; Hardy realizations of all four Landau problems and $`2^n`$; one-sided Legendre sieve on $`[0.87,1]`$ (rational margin $`> 0.014018301`$). | Paper + Exact Python (`verify_parts2to5.py`) |
| **Part VIII · 多项式目标** (`§§30–32`) | 固定奇 $`q > 10^{200}`$ 无条件有限截面 $`M \le 101d/100`$ 函数域假设 S（$`\ll_q q^{-d/500}`$）；截断 Euler 乘积有理模型在全空间破坏衰减（$`\gg_q d`$）；固定 $`q = 3`$ 短记录逐靶幂省、全频均方与至多 $`3^{d/2+o(d)}`$ 例外目标 / Unconditional finite-section Hypothesis S ($`q > 10^{200}`$, $`M \le 101d/100`$, $`\ll_q q^{-d/500}`$); full-space Euler-truncation counterexample ($`\gg_q d`$); fixed-$`q=3`$ short records, mean square & $`\le 3^{d/2+o(d)}`$ exceptions. | Paper + Exact Python (`verify_parts2to5.py`) |
| **Part IX · 算术张量与目标平均** (`§§33–36`) | 双位点算术张量外幂读出配对数 $`g\log 2`$；任意特征 $`p`$ 代数闭域通信下界 $`f_0 \gg (\log t/t)^3`$；目标 Dirichlet 级数 $`\mathcal R(w)`$ 由 $`\zeta`$ 零点留数推出双向振荡 $`\limsup\sqrt N\lambda_{\max}^+(\pm T_N) > 0`$；无条件秩零 Li–Liu–Zhai 假设 1.1、$`\lvert\mathrm{Ш}(E)\rvert \ll_\varepsilon N^{1/2+\varepsilon}`$、Frey 二次扭双边界（$`X \ge N^{1+\delta}`$）及 $`D_n - \sigma Z_n = 1 + o(1)`$ / Two-site ATG exterior power $`g\log 2`$; char-$`p`$ communication bound $`f_0 \gg (\log t/t)^3`$; target Dirichlet oscillations $`\limsup\sqrt N\lambda_{\max}^+(\pm T_N) > 0`$; unconditional rank-0 LLZ Hypothesis 1.1, $`\lvert\mathrm{Ш}(E)\rvert \ll_\varepsilon N^{1/2+\varepsilon}`$, Frey-twist bounds, and $`D_n - \sigma Z_n = 1 + o(1)`$. | Paper + Exact Python (`verify_parts2to5.py`) |

**适用范围 / Scope.** 整数逐靶强哥德巴赫猜想（`1+1`）与截断零点统计量的逐靶正性仍为开放问题；本文各项中央零点密度、均值界与函数域定理均不直接给出每个固定大偶数的素数对正下界。文中将已证有效 abc、Dirichlet GRH、Dedekind ERH、椭圆曲线与 $`\mathrm{Sym}^m`$ 广义 Riemann 猜想、BSD 秩与 $`\mathrm{Ш}`$ 有限性、以及精确低余秩 BSD 作为外部已证定理使用；Gou–Wang–Xu 比值猜想仅用于 Part VI 显式标明的条件推论；旗舰定理 C（Part III）的函数域密一全空间假设 S 为无条件结果。Lean 4.36.0 联合形式化覆盖旗舰定理 A/B 核心与证书（`UniversalTwoTorsion`）、旗舰定理 D 核心与对偶大筛（`CentralZeroDensity`）及算子推论 Part V（`LiLiuOperatorCorollaries`），共计 48 文件 / 358 条源码定理，9 项接口全部消解（仅余 1 道 GRH 解析网格社区任务）；旗舰定理 C 与 Parts VI–IX 尚未形式化。

Pointwise integer binary Goldbach (`1+1`) and pointwise positivity of truncated zero statistics remain open; none of the average, central zero-density, or function-field estimates yields a positive prime-pair lower bound at every large even integer. The monograph uses proved effective `abc`, Dirichlet GRH, Dedekind ERH, elliptic / $`\mathrm{Sym}^m`$ RH, BSD & $`\mathrm{Ш}`$ finiteness, and exact low-corank BSD as standard external theorems; the Gou–Wang–Xu ratios conjecture is invoked only where explicitly labeled in Part VI, and Flagship Theorem C (Part III) is unconditional. The unified Lean 4.36.0 development covers Flagships A–B (`UniversalTwoTorsion`), Flagship D including the discharged dual Fourier large sieve (`CentralZeroDensity`), and Operator Corollaries Part V (`LiLiuOperatorCorollaries`), totaling 48 files / 358 source theorems with 9 discharged interfaces and 1 open GRH analytic community task; Flagship C and Parts VI–IX remain paper-and-replay verified.

## 研究背景与证明方法 / Context and proof method

出发点涵盖 Li–Liu（[2612.01076v1](https://hexagonmath.org/pdf/2612.01076v1)、山东大学预印本 1514 与 2233）、Li–Liu–Zhai（1525）、Zhou 等人（`arXiv:2612.01454v1`）与 Du–Shen–Wang（`arXiv:2612.03481v1`），结合 [Dirichlet GRH](https://math.mit.edu/~drew/erh/) 与已证算术定理栈。各主块方法如下：

- **旗舰定理 A（Part I，`§§2–3`）**：先穷举 2-进局部 Kummer 像全部 135 个拉格朗日子空间并按 $`(\nu, t, u)`$ 分型，再将任意 $`k \ge 0`$ 个奇 $`I^*_{4j+2}`$ 坏位编码为 $`\mathbb{F}_2`$ 上边界图与二次型系统；经特征 2 边界 Schur 补、块正交傅里叶展开与基域扩张下降证明无条件存在满足最小 2-Selmer 秩的局部配置，最后借助已证 GRH/ERH 素数等差数列分布与精确低余秩 BSD 在 $`X \ge C\,4^m\log^4(2NX)`$ 内同时落实 $`r_d \in \{0, 1\}`$ 与 $`\mathrm{Ш}[2] = 0`$。
- **旗舰定理 B（Part II，`§§4–9`）**：对全体 $`E/\mathbb{Q}`$ 构造带混沌跳跃阶梯的无穷次 Poisson 积分测试与 14 项精确有理核证书，在无平方因子双号参数下把临界点推进至 $`X \ge N^{83791/200000}`$；用 1–3 次多项式空间 Loewner 包络、连续一度 Fredholm 谱界与 Hermite 装填锁死无符号全次数壁垒 $`1/\sqrt{6}`$；经固定正支撑裕度与子列紧性确立带号矩界与导子双边锐界、分离全二扭矩 $`M_0, M_1`$，以及单有理 2-扭素数扭精确比例的二次域下降充要判据。
- **旗舰定理 C（Part III，`§§10–13`）**：改用行列式格优先分块（模 $`H`$ 本原行列式线与斜率球相交）组织 Hughes 行列式矩，消除对移位 $`h`$ 无平方因子的要求，从而对一切固定 $`q \ge 3`$（含 $`q = 3, 4`$）在 $`1/3 < a < 1/2`$ 上直接得到 $`O(q^d d^{-B})`$ 密一全空间界；另结合 $`q = 3`$ 等差陪集估计与直接四次矩枚举，在 $`s = 1, 2`$ 显式证伪 Du–Shen–Wang `2612.03481v1` 定理 6.1(1) 的全参数陈述。
- **旗舰定理 D（Part IV，`§§14–17`）**：审计 Zhou 等人 `19/8` 四次矩框架的五组图谱边界与模块化旋转（证 $`u + 2v \ge 1/4`$，增益 $`\theta = 5/8`$），经插值 Fejér/Dirichlet 核把移动区间能量无损压入局部 Hilbert–Schmidt 尾界，得出 $`X^{9/8+\varepsilon}`$、$`\beta < 5/8`$ 与平均孪生界 $`X^{3/8+\varepsilon}/H`$；再以无平方奇素因子半截 Möbius 消去恒等式推导 $`L^{-1+o(1)}`$ 双腿迹替换与精确 $`1/2`$ 阶行列式 $`\cos x\,\sinh(x)/x`$（$`x = \sqrt{Sz}/6`$）。
- **算子推论（Parts V–IX，`§§18–36`）**：依次展开（V）移位条带逐块去对角、免对角双导子 $`T_N^{\mathrm{2cond}}`$、Beta 算子锐利 Schatten 阶、中央压缩 $`O(S)`$ 与二分秩二差异迹转移、$`Y = N^{1/3}`$ 除数剥离及法向微分截断零点判据；（VI）比值模型无条件 HS 比较、GWX 条件推论与速率反例；（VII）免对角奇一阶矩、Landau/$`2^n`$ Hardy 实现与 Legendre $`[0.87, 1]`$ 单侧筛；（VIII）固定奇 $`q > 10^{200}`$ 有限截面假设 S、全空间截断 Euler 反例与 $`q = 3`$ 界；（IX）双位点算术张量外幂、任意特征 $`p`$ 通信下界、目标 Dirichlet 级数双向谱振荡及无条件秩零 LLZ 假设 1.1 / Frey 扭双边界。

Building on Li–Liu ([2612.01076v1](https://hexagonmath.org/pdf/2612.01076v1), Shandong Univ. 1514 & 2233), Li–Liu–Zhai (1525), Zhou et al. (`2612.01454v1`), and Du–Shen–Wang (`2612.03481v1`) alongside [Dirichlet GRH](https://math.mit.edu/~drew/erh/) and the established arithmetic theorems, the monograph combines four flagship engines (Parts I–IV) with the streamlined five-part Li–Liu operator toolkit (Parts V–IX): **(A)** complete classification of the 135 dyadic Lagrangians, characteristic-2 bordered Schur reduction, block-orthogonal Fourier expansion, and arbitrary-$`k`$ binary descent coupled with prime-progression equidistribution and exact low-corank BSD; **(B)** an infinite-degree Poisson-integral test with a 14-term exact rational kernel reaching $`N^{83791/200000}`$, Loewner/Fredholm/Hermite bounds pinning the unsigned wall $`1/\sqrt{6}`$, conductor and separated $`M_0, M_1`$ bounds, and a quadratic-field descent criterion for single-2-torsion prime twists; **(C)** determinant-lattice-first Hughes determinant moments handling arbitrary non-squarefree shifts $`h`$ for every fixed $`q \ge 3`$, plus direct fourth-moment enumeration refuting the unrestricted statement of Du–Shen–Wang Theorem 6.1(1); **(D)** audited $`19/8`$ fourth-moment graph bounds ($`u+2v \ge 1/4`$) coupled with sharp moving-window Dirichlet-kernel compression yielding $`X^{9/8+\varepsilon}`$ / $`\beta < 5/8`$, half-cut Möbius cancellation for $`L^{-1+o(1)}`$ trace replacement, and exact discrete-to-continuum Fredholm determinant $`\cos x\,\sinh(x)/x`$ ($`x = \sqrt{Sz}/6`$); followed by Parts V–IX.

## 构建与核验 / Build and verification

### 论文与确定性有限核验 / Paper and exact finite checks

三份 Python 核验脚本均完全使用 Python 3 标准库与精确整数/有理运算编写（零浮点常量、零 `Div`/`FloorDiv` 除法 AST 节点、零第三方包），分别覆盖：

- [`scripts/verify_flagships.py`](scripts/verify_flagships.py)：**四大旗舰主定理（Parts I–IV）**——135 个二进拉格朗日分类与 $`k = 5..12`$ 形式满秩矩阵和具体曲线 2-Selmer 计算；1–3 次 Loewner 包络、14 项 Poisson 精确有理盈余与 $`0.166691 / 0.125603 / 0.01408`$ 比例证书、单二扭 $`q = 17`$ vs $`q = 41`$ 校验及连续一度 Fredholm 谱隙；Du–Shen–Wang $`s = 1, 2`$ 精确四次矩与全支撑符号反例、$`q = 3, 4`$ 共 108 行有限次矩表（`all`/`sf`/`rep`/`irr`）；无平方奇素因子半截消去、离散 Green/刚度 Fredholm 行列式与未配对零点微扰见证、$`19/8`$ 五组图谱顶点与 8,256 条单射旋转、移动窗精确重叠积分及 $`9/8`$ 零点密度斜率检验；
- [`scripts/verify.py`](scripts/verify.py)：算子推论 Part V（103 个偶数导子统计、179,508 中央格、4,836 形式对数反射、筛恒等式、差异矩阵与有限门槛）；
- [`scripts/verify_parts2to5.py`](scripts/verify_parts2to5.py)：算子推论 Parts VI–IX（Euler 有理恒等式、一阶矩有限修正、Legendre 短侧精确有理下界 $`> 0.014018301`$、有限域有理模型与 $`q = 3`$ 有限矩阵检验、外幂计分与 Mersenne/Fermat 简单素因子校验）。

三份脚本均仅验证有限恒等式、精确枚举与有理不等式，不验证渐近估计或外部定理。独立隔离双回放均与存档日志逐字节一致：

All three verification scripts use only the Python 3 standard library with exact integer and rational arithmetic (zero floating-point constants, zero true-division/floor-division AST nodes, zero external packages). They verify finite identities, enumerations, and exact rational inequalities across Flagships A–D (Parts I–IV), Operator Corollaries Part V, and Operator Corollaries Parts VI–IX respectively, without verifying asymptotic estimates or external theorems. Independent isolated runs match the archived logs byte-for-byte:

```sh
python3 -I -B scripts/verify_flagships.py | cmp - scripts/verify_flagships.log
python3 -I -B scripts/verify.py | cmp - scripts/verify.log
python3 -I -B scripts/verify_parts2to5.py | cmp - scripts/verify_parts2to5.log
shasum -a 256 scripts/verify_flagships.log scripts/verify.log scripts/verify_parts2to5.log
(cd paper && for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1; done)
```

- `scripts/verify_flagships.log` SHA-256：`76991a663e3312d0c1cfd8cc23f9904377e09747c899982a750523d7a29fb2ca`
- `scripts/verify.log` SHA-256：`2dcd29e5c1d78a570a63c2a9e7ac47c22bfb439fa44fd56cfeb6d807b959d678`
- `scripts/verify_parts2to5.log` SHA-256：`659434e35d78ed982bd98a192977ef04bb104a333d7c8c5f61728ca59d0e97b9`

### Lean 4.36.0 三库联合形式化与社区任务 / Unified Three-Library Lean 4.36.0 Formalization (P+L)

[旗舰 A/B 库 / UniversalTwoTorsion](lean/UniversalTwoTorsion.lean) · [旗舰 D 库 / CentralZeroDensity](lean/CentralZeroDensity.lean) · [算子推论 Part V 库 / LiLiuOperatorCorollaries](lean/LiLiuOperatorCorollaries.lean) · [联合编译、内核重放与六内核审计 / Unified 6-Kernel Audit Log](scripts/lean_verify.log) · [社区任务 / Tasks](community_tasks/MANIFEST.md)

工程固定于 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（[`lean-toolchain`](lean-toolchain)、[`lakefile.toml`](lakefile.toml)、[`lake-manifest.json`](lake-manifest.json)），共含 **48 份核心 Lean 源码、7,185 行、358 条源码定理/引理（440 条内核公开定理常量）**，全部满足零错误、零警告、零 `sorry`/`admit`/`native_decide`/`Float`/自定义公理；**48/48** 逐模块串行 `lake env leanchecker -v` 内核重放通过，**440/440** 全量 `Lean.collectAxioms` 审计严格限于 `[propext, Classical.choice, Quot.sound]`，且**全部三个库均独立通过六内核验证**（`Lean default`、`Lean paranoid`、`lean4lean`、`nanoda`、`con-leche --verified`、`con-ron --verified`：三库均 **6/6 ACCEPTED**，导出声明依次为 60,092 / 47,123 / 41,939 条；`scripts/lean_verify.log` SHA-256：`e637b554ad668f17adbdcffddff1d72b50727d3594b143ba025b0d7673c2b816`）。全部 **9 项**代数/调和分析/归约接口均已完全消解并集成入库，仅余 **1 道** 480 分纯 Mathlib 社区任务（[`Task01_CentralZeroDensityGridTask.lean`](community_tasks/Task01_CentralZeroDensityGridTask.lean)，从 `PrimitiveGRH` 推出 `GridTask`）。

Pinned to Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the unified workspace compiles **48 core Lean files (7,185 lines, 358 source theorems/lemmas, 440 kernel theorem constants)** across three libraries with zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/`Float`/custom axioms, **48/48** serial per-module `lake env leanchecker -v` passes, **440/440** exhaustive `Lean.collectAxioms` checks strictly contained in `[propext, Classical.choice, Quot.sound]`, and **independent 6-kernel acceptance across all three libraries** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, **6/6 ACCEPTED** on 60,092 / 47,123 / 41,939 exported declarations; `scripts/lean_verify.log` SHA-256: `e637b554ad668f17adbdcffddff1d72b50727d3594b143ba025b0d7673c2b816`). All **9** algebraic, harmonic, and reduction interfaces have been discharged and integrated, leaving only **1** open 480-point pure-Mathlib community task ([`Task01_CentralZeroDensityGridTask.lean`](community_tasks/Task01_CentralZeroDensityGridTask.lean), deducing `GridTask` from `PrimitiveGRH`).

| Lean 4.36.0 库 / Library | 对应定理 / Target Theorems | 规模与六内核状态 / Scale & 6-Kernel Audit | 核心形式化内容与接口状态 / Formalized Core & Interface Status |
| --- | --- | --- | --- |
| [`UniversalTwoTorsion`](lean/UniversalTwoTorsion.lean) | 旗舰定理 A 与 B 核心证书 / Flagship A & B certificates | 30 files · 3,799 lines · 189 thms (218 kernel · 41,939 exported · **6/6 kernels**) | 135 个二进拉格朗日子空间目录（`VirtualTable`）、特征 2 边界 Schur 补与任意 $`k`$ 二元下降（`Graph*`、`Assembly`）、$`N^{83791/200000}`$ 精确盈余与三大窗口比例证书（`Certificate`、`Proportions`）、Hermite 装填与迹转移（`Hermite`、`Transfer`）；**`UniformFourier`（`FourierProof`）与 `UniformPointCount`（`PointCountProof`, $`C(s) = 2^s(2s+4)^s`$）均已完全消解，零输入无条件导出 `universalBinary_unconditional` 与 `universalBinary_closed`（0 开放接口）** / 135 dyadic Lagrangians, char-2 Schur & arbitrary-$`k`$ binary descent, $`N^{83791/200000}`$ surplus & proportion certificates, Hermite packing & trace transfer; **both `UniformFourier` and `UniformPointCount` discharged, closing zero-input unconditional `universalBinary_unconditional` & `universalBinary_closed` (0 open interfaces)**. |
| [`CentralZeroDensity`](lean/CentralZeroDensity.lean) | 旗舰定理 D 核心、对偶大筛与 `GridTask` / Flagship D core, dual large sieve & `GridTask` | 34 files · 5,704 lines · 275 thms (**10/10 interfaces discharged**, 0 open tasks, [log](scripts/grid_poisson_verify.log)) | $`19/8`$ 五组图谱与线性松弛（`Engine`：`three_eighths_rank`）、移动区间 Dirichlet 核压缩（`Window`：`moving_window`）、零点密度 $`9/8`$ 与平均孪生分岔（`Density`：`nine_eighths`、`twin_crossover`、`window_to_nine_eighths`）、半截 Möbius 消去与块行列式下界（`Algebra`：`half_cut`、`block_det`）、对偶 Fourier 大筛 `Sampling 16`（`Sampling`），以及**已从 `PrimitiveGRH` 无额外假设完整闭合的原最后 1 道社区任务 `proved_GridTask`（`GridTask`：更强 `grid_six` 达 $`C\log^6(3X)`$，6/6 独立内核验收，Apache 2.0 归属见 `LICENSE-GridTask`）** / $`19/8`$ five-group rank engine, moving-window Dirichlet compression, $`9/8`$ density & twin crossover, half-cut cancellation & block determinant, dual Fourier large sieve `Sampling 16`, and **fully discharged `proved_GridTask` from `PrimitiveGRH` alone (`GridTask`, stronger `C log^6(3X)` bound, 6/6 independent kernels accepted; 0 remaining open tasks)** |
| [`LiLiuOperatorCorollaries`](lean/LiLiuOperatorCorollaries.lean) | 算子推论 Part V (`§§18–23`) / Operator Corollaries Part V | 11 files · 2,256 lines · 104 thms (122 kernel · 60,092 exported · **6/6 kernels**) | 移位条带、免对角双导子、Beta 谱阶、中央压缩与差异迹转移、$`Y = N^{1/3}`$ 除数剥离、法向微分单侧截断零点判据与条件合取 `all_six_corollaries`；**原全部 6 项解析输入归约（`proved_ShiftedStripAnalyticInput` 至 `proved_ZeroSumTruncationInput`）均已完全消解并集成于 [`AnalyticInputReductions.lean`](lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean)（0 开放归约任务）** / Shifted strip, two-conductor family, Beta spectra, central compression, short-divisor peeling, directional zero threshold, and `all_six_corollaries`; **all 6 original analytic-input reductions discharged and integrated in `AnalyticInputReductions.lean` (0 remaining open reduction tasks)**. |
| [`Poisson`](lean/Poisson.lean) | 旗舰定理 B 带宽极值、SDP 对偶与真 $`\pm 1`$ 符号 SOS 扭曲证书 / Flagship B bandwidth wall, SDP duality & true $`\pm 1`$ sign-SOS certificates | 31 files · 2,504 lines · 119 thms (`warningAsError = true`, 30/30 `leanchecker -v`, [log](scripts/poisson_verify.log)) | 真 $`w^2=1`$ 乘性 SOS 严格击破原 $`0.41894634272455`$ 至 **`0.41894594`**（`Wide.improved`，旧 `P` 至 `0.41894628` `Hankel.improved`）、偶 `w_D=+1` 至 **`1.45763`**（`Short.improved`）、真 $`\pm 1`$ 符号锥下界 $`x > 50/121 \approx 0.41322314`$（`Reflection`, `Analytic`）以及全部 6 项 `SO`/`USp` 比例刷新（`SO/USp`: $`3/4`$ **`0.166836/0.166828`**, $`2/3`$ **`0.126386/0.126319`**, $`1/2`$ **`0.025 (1/40, +48.9%) / 0.024 (3/125, +44.0%)`**） / True $`w^2=1`$ multiplicative SOS strictly breaks $`0.41894634272455`$ to **`0.41894594`** (`Wide.improved`), even `w_D=+1` to **`1.45763`** (`Short.improved`), true $`\pm 1`$ sign-cone lower bound $`x > 50/121`$ (`Reflection`, `Analytic`), and all 6 `SO`/`USp` proportions upgraded (`1/2`: **`0.025` / `0.024`**). |
| [`ShortArcZeroDensity`](lean/ShortArcZeroDensity.lean) | 旗舰定理 D 短弧质量方和与窄带突破 / Flagship D short-arc mass & zero-density breakthrough | 6 files · 500 lines · 32 thms (`warningAsError = true`, 5/5 `leanchecker -v`, **6/6 kernels**, [log](scripts/shortarc_verify.log)) | 击碎原 $`X^{9/8+\varepsilon}`$ 至 $`X^{39/35+\varepsilon}`$、平均孪生 $`X^{-3/8+\varepsilon}`$ 至 $`X^{-5/12+\varepsilon}`$（$`H = X^{3/4}`$）、受限靶窄右带 $`X^{3/8+\beta}`$ 至 $`X^{1/3+\beta+\varepsilon}`$（$`0 \le \beta < 1/5`$）；含 `Band`, `Wall`, `Spectral`, `Restricted`, `Dyadic` 五模块 / Smashes $`X^{9/8+\varepsilon}`$ to $`X^{39/35+\varepsilon}`$, averaged twin $`X^{-3/8+\varepsilon}`$ to $`X^{-5/12+\varepsilon}`$ ($`H = X^{3/4}`$), and restricted-target right strip $`X^{3/8+\beta}`$ to $`X^{1/3+\beta+\varepsilon}`$ ($`0 \le \beta < 1/5`$) across `Band`, `Wall`, `Spectral`, `Restricted`, `Dyadic`. |
| [`MultiModulus`](lean/MultiModulus.lean) | 多模 Li–Liu 算子与 Legendre 短边压榨 / Multi-modulus Li–Liu operators & Legendre short-side squeeze | 6 files · 569 lines · 46 thms (`warningAsError = true`, 5/5 `leanchecker -v`, [log](scripts/multimod_verify.log)) | 多模线性组合 $`T_c = \sum c_k T_{kN}^{[N]}`$（移位条带 $`S\sqrt{\ell/\log\ell}`$、$`\lVert T_c C\rVert \ll_m S`$、`Projection`, `Brun`）、Legendre 短边 $`a = 0.87 \to 113/125 = 0.904`$ 与对偶上限 $`a < 0.944`$（`ShortSide`, `Balanced`）及全圆周去 $`B_*`$ 压缩（`Compression`） / Multi-modulus operators $`T_c = \sum c_k T_{kN}^{[N]}`$ (`Projection`, `Brun`), Legendre short-side $`a = 0.87 \to 0.904`$ and dual ceiling $`a < 0.944`$ (`ShortSide`, `Balanced`), and full-circle $`B_*`$ removal (`Compression`). |
| [`GRHClassicalSuite`](lean/GRHClassicalSuite.lean) | 经典 GRH 解析数论套件、`grid_four` 与 `ShortDivisor` 接口修正 / Classical GRH analytic NT suite, `grid_four` & `ShortDivisor` fix | 51 files · 7,324 lines · 342 thms (`warningAsError = true`, **6/6 kernels** 82,217 decls, [log](scripts/grhclassical_verify.log)) | 仅由 `PrimitiveGRH` 推出：无条件证伪原 `HasSum` 版 `ShortDivisorAnalyticInput`（`shortDivisorAnalyticInput_false`）并证明修正的有序部分和版 `proved_ShortDivisorAnalyticInputTendsto`；收紧网格至 **`grid_four`**（$`C\log^4(3X)`$）；完整形式化 PNT-in-APs、短区间素数 $`10^{19}\sqrt{x}\log^2 x`$、Bombieri–Vinogradov $`\theta=1/2`$、Littlewood $`1/\zeta(s)`$ 与 Mertens $`O_\varepsilon(X^{1/2+\varepsilon})`$（Apache 2.0 归属见 `GRHClassical/LICENSE`） / Strictly from `PrimitiveGRH` alone: unconditionally disproves `HasSum` `ShortDivisorAnalyticInput` (`shortDivisorAnalyticInput_false`), proves ordered-partial-sum `proved_ShortDivisorAnalyticInputTendsto`, tightens `grid_six` to **`grid_four`** ($`C\log^4(3X)`$), and formalizes PNT-in-APs, short-interval primes, Bombieri–Vinogradov $`\theta=1/2`$, Littlewood $`1/\zeta(s)`$, and Mertens $`O_\varepsilon(X^{1/2+\varepsilon})`$. |
| [`FixedResidueHughes`](lean/FixedResidueHughes.lean) | 固定剩余类超半程与整数移位条带指数压缩 / Fixed-residue beyond-$`1/2`$ & integer shifted-strip compression | 4 files · 630 lines · 56 thms (`warningAsError = true`, 4/4 `leanchecker -v`, [log](scripts/fixedhughes_verify.log)) | 整数 Li–Liu 移位条带压至 $`\exp(-P^\beta)`$（全体 $`0 < \beta < \kappa < 1`$）、固定剩余类 $`\mathbb{Z}`$ $`\theta < 91/180`$ 与径向 $`\mathbb{Z}[i]`$ $`\theta < 189826/379629`$，以及平方模精确 $`\mathbb{E}[m^2]`$ 闭式（`Exponents`, `Kloosterman`, `LargeShift`） / Integer Li–Liu shifted-strip norm $`\exp(-P^\beta)`$ for all $`0 < \beta < \kappa < 1`$, fixed-residue $`\mathbb{Z}`$ $`\theta < 91/180`$ and radial $`\mathbb{Z}[i]`$ $`\theta < 189826/379629`$, and exact square-modulus $`\mathbb{E}[m^2]`$ closed form (`Exponents`, `Kloosterman`, `LargeShift`). |

复现构建与审计命令 / Build and audit commands:

```sh
lake build LiLiuOperatorCorollaries CentralZeroDensity UniversalTwoTorsion LiLiuOperatorCorollaries.VerifyAll
lake env lean community_tasks/Task01_CentralZeroDensityGridTask.lean
shasum -a 256 scripts/lean_verify.log
```

## 提交与贡献 / Contributions and milestones

| 时间 / Time (UTC+08:00) | 作者 / Author | 事件与证据 / Event and evidence |
| --- | --- | --- |
| 2026-12-25 22:26 | OurGoldbachProofs | 第一部首发：18 页 PDF、中文推导与纯标准库精确回放（`scripts/verify.log`） |
| 2026-12-25 22:50 | OurGoldbachProofs | 第一部升级为 `P+L`：Lean 4.36.0 核心库 10 文件 / 98 条定理零公理审计与 6 道 480 分纯 Mathlib 社区任务（[MANIFEST.md](community_tasks/MANIFEST.md)） |
| 2026-12-25 22:57 | OurGoldbachProofs | 原地合入第二至五部：33 页零警告零溢出框五部合稿、完整五部中文推导与零浮点双回放（[verify_parts2to5.log](scripts/verify_parts2to5.log)） |
| 2026-12-26 03:57 | OurGoldbachProofs | 原地升级为**四大旗舰主定理（Parts I–IV）+ 精炼五部算子推论（Parts V–IX）九部合稿**：76 页零警告 AMS PDF（*Short Twists and Prime Correlations*）、[MANUSCRIPT.md](MANUSCRIPT.md)、零浮点旗舰双回放（[verify_flagships.log](scripts/verify_flagships.log)），并合入 Lean 4.36.0 三库联合形式化（48 文件 / 7,185 行 / 358 条源码定理 / 440 条内核常量，**48/48 `leanchecker -v`、440/440 标准公理与三库全量 6/6 独立内核验证**，9 项接口全部消解含零输入 `universalBinary_closed`、`Sampling 16` 与 6 项 Part V 归约，仅余 1 道 GRH 社区任务，[lean_verify.log](scripts/lean_verify.log)） |
| 2026-12-26 04:38 | OurGoldbachProofs | 原地追加第四个 Lean 4.36.0 库 [`Poisson`](lean/Poisson.lean)（7 文件 / 375 行 / 17 条定理，`warningAsError = true`，17/17 `#print axioms` 严格标准，[poisson_verify.log](scripts/poisson_verify.log)），固定 `GL_2`/`GL_3` Poisson 极值带宽 $`c(\kappa) = \sqrt{\kappa^2+2}-\kappa`$、USp $`x = 0.42154`$ 与混合 $`x = 0.4189515`$ / Schur 格证书 |
| 2026-12-26 05:22 | OurGoldbachProofs | **里程碑：10/10 接口全消解，0 开放社区任务**——原地合入 `GridTask` 证明模块（27 新文件，从 `PrimitiveGRH` 导出更强 `grid_six` 达 $`C\log^6(3X)`$，6/6 独立内核验收）并升级 `Poisson` 至 16 文件 / 1,392 行 / 66 条定理（Hahn–Banach SDP 对偶、$`\pm 1`$ 符号锥分离 $`14/9 < 2\sqrt{6}/3`$、$`2000/4777`$、混合 SO $`0.41894635`$ 与全部 6 项比例提升）；联合构建 18,351 任务零警告零错误通过（[grid_poisson_verify.log](scripts/grid_poisson_verify.log)） |
| 2026-12-26 05:27 | OurGoldbachProofs | 原地追加第五个 Lean 4.36.0 库 [`ShortArcZeroDensity`](lean/ShortArcZeroDensity.lean)（6 文件 / 500 行 / 32 条定理，`warningAsError = true`，5/5 `leanchecker -v`，**6/6 独立内核验收**，[shortarc_verify.log](scripts/shortarc_verify.log)），记录 $`X^{39/35+\varepsilon}`$ 中央零点密度、$`X^{-5/12+\varepsilon}`$ 平均孪生与 $`X^{1/3+\beta+\varepsilon}`$ 窄右带突破 |
| 2026-12-26 05:29 | OurGoldbachProofs | 原地追加第六个 Lean 4.36.0 库 [`MultiModulus`](lean/MultiModulus.lean)（6 文件 / 569 行 / 46 条定理，`warningAsError = true`，5/5 `leanchecker -v` 通过，[multimod_verify.log](scripts/multimod_verify.log)），记录多模 Li–Liu 算子 $`S\sqrt{\ell/\log\ell}`$、Legendre 短边 $`a = 0.904`$ 与去 $`B_*`$ 压缩 |
| 2026-12-26 05:54 | OurGoldbachProofs | 原地追加第七个 Lean 4.36.0 库 [`GRHClassicalSuite`](lean/GRHClassicalSuite.lean)（51 文件 / 7,324 行 / 342 条定理，`warningAsError = true`，**6/6 独立内核验收 82,217 decls**，[grhclassical_verify.log](scripts/grhclassical_verify.log)）：证伪 `HasSum` 版 `ShortDivisorAnalyticInput` 并证修正版 `Tendsto`、收紧 **`grid_four`**（$`C\log^4(3X)`$），补齐经典 GRH PNT-in-APs / BV / Littlewood / Mertens 套件；`#20` 现为 **154 Lean 文件 / 21,544 行 / 1,053 条定理与引理** |
| 2026-12-26 06:01 | OurGoldbachProofs | 原地追加第八个 Lean 4.36.0 库 [`FixedResidueHughes`](lean/FixedResidueHughes.lean)（4 文件 / 630 行 / 56 条定理，`warningAsError = true`，4/4 `leanchecker -v` 通过，[fixedhughes_verify.log](scripts/fixedhughes_verify.log)）：整数移位条带 $`\exp(-P^\beta)`$（$`0 < \beta < \kappa < 1`$）、固定剩余类 $`\mathbb{Z}`$ $`91/180`$ 与径向 $`\mathbb{Z}[i]`$ $`189826/379629`$；`#20` 现为 **158 Lean 文件 / 22,174 行 / 1,109 条定理与引理** |
| 2026-12-26 06:09 | OurGoldbachProofs | 原地升级 [`Poisson`](lean/Poisson.lean) 至 31 文件 / 2,504 行 / 119 条定理（`warningAsError = true`，30/30 `leanchecker -v` PASS，[poisson_verify.log](scripts/poisson_verify.log)）：真 $`w^2=1`$ 乘性 SOS 击破原 $`0.41894634`$ 至 **`0.41894594`**、偶 $`1.45763`$、$`x > 50/121`$，且全 6 项 `SO`/`USp` 比例跃升（$`1/2`$: **`0.025/0.024`**）；`#20` 现为 **173 Lean 文件 / 23,286 行 / 1,162 条定理与引理** |
| 2026-12-26 06:18 | OurGoldbachProofs | 原地追加第九个 6 内核 Lean 4.36.0 库 [`LiLiuMultiMod`](lean/LiLiuMultiMod.lean)（`LiLiuMultiMod`, `LegendreSqueeze`, `HigherOrderDet`, `PriceLedger`, `Pointwise`；5 文件 / 511 行 / 52 条定理，18,260 jobs，`warningAsError = true`，5/5 `leanchecker -v` PASS，52/52 标准公理，**6/6 独立内核验收 30/30**，[multimod_legendre_verify.log](scripts/multimod_legendre_verify.log)）：多模精确秩-2 余项与无条件实下界、Legendre 区间 **`a_* ∈ [10/11, 457/500]`**（$`457/500`$ 由 14,028 行 Voronoi 对偶排除）与 6 条同时上下削减、$`m=2`$ 严格右零点 **`59/56 → 79/75`** 并修正阶数 typo 至 $`1/(2m)`$；`#20` 现为 **178 Lean 文件 / 23,797 行 / 1,214 条定理与引理** |
| 2026-12-26 06:26 | OurGoldbachProofs | 原地追加第十个 6 内核 Lean 4.36.0 库 [`GRHPillarsSuite`](lean/GRHPillarsSuite.lean)（`GRHPillars` + Apache 2.0 `LICENSE`；64 文件 / 443 条手写定理，18,380 jobs，`warningAsError = true`，65/65 `leanchecker -v` PASS，869/869 标准公理，**6/6 独立内核验收 82,488–82,489 decls**，[grhpillars_verify.log](scripts/grhpillars_verify.log)）：仅由 `PrimitiveGRH` 推出临界线广义 Lindelöf（含 $`\mathrm{Re}\,s = 1/2`$）、Twisted/AP Mertens 与 $`1/L(1,\chi)`$ 级数、Littlewood $`L(1,\chi)`$ 双侧界、一致 Schoenfeld 尺度 $`\pi(x;q,a) = \mathrm{li}_2(x)/\varphi(q) + O(\sqrt{x}\log x)`$，并用 `SeriesAudit.lean` 标定下游 `PeelTransfer` 裸 `tsum` 陷阱（$`\sum' = 0`$ vs 有序极限 $`-1`$）；`#20` 现为 **242 Lean 文件 / 1,657 条定理与引理** |
| 2026-12-26 06:32 | OurGoldbachProofs | 原地追加第 11、12 个 6 内核 Lean 4.36.0 库 [`AffineShiftedStrip`](lean/AffineShiftedStrip.lean)（50 文件 / 7,100 行 / 465 条定理）与 [`PoissonMaster`](lean/PoissonMaster.lean)（34 文件 / 4,162 行 / 240 条定理）（合计 **84 文件 / 11,262 行 / 705 条手写定理**，18,419 jobs，`warningAsError = true`，84/84 `leanchecker -v` PASS，705/705 标准公理，**6/6 独立内核验收 68,779–68,780 decls**，[affine_poisson_master_verify.log](scripts/affine_poisson_master_verify.log)）：`AffineShiftedStrip` 含 CRT 单位相交、Kloosterman 四次矩、无 Weil 紧致性 `Op Atext` 无界性、$`q=2`$ `Op B` 共振失效与 3 条 Type-A 壁垒；`PoissonMaster` 提供抽象 `SignedGram` / `SchurContinuous` / `MarkedJumps` / `EventTiers` / `MasterTheorem` 6 内核主干（与既有 `Poisson` v3 的 $`0.41894594`$ SOS 并存）；`#20` 现为 **326 Lean 文件 / 2,362 条定理与引理** |
| 2026-12-26 06:36 | OurGoldbachProofs | 原地追加第 13 个 6 内核 Lean 4.36.0 库 `ShortArcSpectral`（[`lean/ShortArcSpectral/`](lean/ShortArcSpectral/)；11 文件 / 1,046 行 / 81 条定理，2,058 jobs，`warningAsError = true`，11/11 `leanchecker -v` PASS，81/81 标准公理，**6/6 独立内核验收 9,114–9,115 decls**，[shortarc_spectral_verify.log](scripts/shortarc_spectral_verify.log)）：中心主尺度峰值截断、临界 Schur+四次矩端点刚性、四步 Dirichlet 截断修正、移动窗 Gram、精确 $`P(\beta)`$ 包络、GRH 短区间密一与 Frey 2-下降锐利边界；`#20` 现为 **337 Lean 文件 / 2,443 条定理与引理** |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (76 pp.)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助整理证明、形式化、编辑与编写核验程序。 / AI assisted with proof organization, Lean formalization, editing, and finite checks.

```bibtex
@unpublished{OurGoldbachProofs2026LiLiu,
  author = {{OurGoldbachProofs}},
  title = {Short Twists and Prime Correlations},
  year = {2026},
  month = dec,
  note = {Unreviewed preprint (76 pp., 9 parts: Four Flagship Main Theorems and streamlined Li--Liu operator corollaries; three-library Lean 4.36.0 formalization), anon-manuscript/20-li-liu-operator-corollaries}
}
```
