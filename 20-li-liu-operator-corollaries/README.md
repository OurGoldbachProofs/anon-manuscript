# Li–Liu 算子推论 / Corollaries on the Li–Liu Operator

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 未经同行评议 / Unreviewed preprint · P+L（第一部 Lean 4.36.0 已核验 / Part I formalized in Lean 4.36.0）**

[英文论文 / PDF · 33 pp.](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文推导 / Chinese notebook](MANUSCRIPT.md) · [第一部核验 / Part I checks](scripts/verify.py) · [第二至五部核验 / Parts II–V checks](scripts/verify_parts2to5.py) · [Lean 4.36.0 核心库 / Lean library](lean/LiLiuOperatorCorollaries.lean) · [社区任务 / Community tasks](community_tasks/MANIFEST.md)

对固定偶数 $`N`$，Li 与 Liu 将加权 Goldbach 误差写成 Hardy 空间的一个矩阵元。本稿分五部系统考察这一算子框架能检测多少素数与反射对的相关信息：第一部在移位条带上逐块去对角并确立中央压缩、短除数剥离与单侧截断零点判据（核心推导已由 Lean 4.36.0 核验 98 条定理并留出 6 道 480 分纯 Mathlib 社区任务）；第二至五部进一步展开比值主项比较与谱异常值、免对角一阶矩与 Landau / Legendre 窗口、固定有限域多项式环上首个无条件有限截面假设 S，以及算术张量外幂、通信下界、目标 Dirichlet 级数与秩零椭圆曲线 BSD / Frey 扭的精确边界。

For a fixed even target $`N`$, Li and Liu express the weighted Goldbach error as a Hardy space matrix element. Across five parts, this monograph determines how much prime-reflection correlation spectral and moment estimates detect: Part I moves the Hardy strip, removes the arithmetic diagonal, establishes central compression, short-divisor peeling, and a one-sided truncated-zero criterion (with 98 Lean 4.36.0 theorems and 6 standalone 480-point Mathlib community tasks); Parts II–V treat ratios main-term comparisons and spectral outliers, diagonal-free first moments and Landau / Legendre windows, unconditional finite-section Hypothesis S over fixed finite-field polynomial rings, and arithmetic exterior powers, communication bounds, target Dirichlet series, and rank-zero elliptic BSD / Frey-twist bounds.

## 主要结果 / Main results

记 $`L=\log N`$，$`\ell=\log L`$，$`S=\mathfrak S(N)`$ 为奇异级数，$`\mathcal Q=\lVert v_{\phi,W}\rVert^2`$。第一部在移位条带 $`a=1/2-1/(4\ell)`$ 与中央压缩上分别给出全空间与迹范数上界：

Here $`S=\mathfrak S(N)`$ is the Goldbach singular series and $`L=\log N`$, $`\ell=\log L`$. Part I proves the shifted-strip full-space bound and central-compression trace bound:

```math
\mathcal Q\lVert T_{N,W}\rVert\ll_{\phi,m} S\ell,
\qquad
\lVert CT_N C\rVert_1\ll S.
```

| 部与位置 / Part & Location | 核心结论 / Main Result | 核验 / Verification |
| --- | --- | --- |
| **Part I** · Thm. 2.1 (§2) | 移带去对角将规范化全空间界压至 $`O_{\phi,m}(S\ell)`$，谱积保证宽度提高 $`L^4/(S^2\ell^2)`$ 倍 / Shifted-strip block subtraction gives $`O_{\phi,m}(S\ell)`$, improving guaranteed width by $`L^4/(S^2\ell^2)`$. | Paper + Exact Python + **Lean 4.36.0** |
| **Part I** · Thm. 3.1 (§3) | 双模相减 $`T_N^{\mathrm{2cond}}=T_N-T_{2N}^{[N]}`$ 彻底消去算术对角，两奇特征族平均对数导子差为 $`2\log 2`$ 含 $`2^a, 2p^e`$ 显式修正 / Two-conductor subtraction eliminates the diagonal with exact mean log-conductor shift $`2\log 2`$ and $`2^a, 2p^e`$ corrections. | Paper + Exact Python + **Lean 4.36.0** |
| **Part I** · Thm. 4.1 (§4) | 两个 Beta 算子 $`\mathcal K_N, K_N^\Delta`$ 均单射、自伴、迹类且正负谱均无限，原条带算子/HS/迹范数锐利阶分别为 $`(L, L^{3/2}, L^2)`$ 与 $`(S, \sqrt L, L)`$ / Both Beta operators are injective self-adjoint trace class with infinite spectra of both signs and sharp norms $`(L, L^{3/2}, L^2)`$ and $`(S, \sqrt L, L)`$. | Paper + Exact Python + **Lean 4.36.0** |
| **Part I** · Thm. 5.1 (§5) | 中央压缩满足 $`\lVert C T_N C\rVert_1 \ll S`$；区间差异 $`d`$ 与总变差 $`V`$ 给出锐利迹界 $`O(d(1+\log(V/d)))`$（交错原子达到对数因子） / Central compression has trace norm $`O(S)`$, with sharp discrepancy-to-trace transfer $`O(d(1+\log(V/d)))`$ attained by alternating atoms. | Paper + Exact Python + **Lean 4.36.0** |
| **Part I** · Thm. 6.1 (§6) | 直接从 $`\Lambda=\mu*\log`$ 剥离 $`d\le N^{1/3}`$ 除数，中心化带号尾在迹范数 $`O_\delta(N^{-1/6+\delta})`$ 内逼近 $`C T_N C`$ / Peeling $`d\le N^{1/3}`$ from $`\mu*\log`$ isolates a centered signed tail within $`O_\delta(N^{-1/6+\delta})`$ in trace norm. | Paper + Exact Python + **Lean 4.36.0** |
| **Part I** · Thm. 7.1 (§7) | 扣高次素幂并取法向微分 $`\mathcal E=1+u\partial_u+v\partial_v`$ 消同高零点对；对整数 $`r>(A+2)/b`$，单侧截断统计量 $`\lambda_{\max}(Z_*)>L^{-A}`$ 推出 $`\gg_f NS/L^{A+2}`$ 个有序素数对；并给出 $`N=2^k`$ 裸零点差反例 / Removing proper prime powers and applying $`\mathcal E`$, $`\lambda_{\max}(Z_*)>L^{-A}`$ implies $`\gg_f NS/L^{A+2}`$ ordered prime pairs; bare zero sums differ at $`N=2^k`$. | Paper + Exact Python + **Lean 4.36.0** |
| **Part II** · Thms. 8.1–10.1 (§§8–10) | 两类比值模型算子的 Hilbert–Schmidt 差无条件为 $`O_\varepsilon(N^{-1+\varepsilon})`$；Gou–Wang–Xu 比值猜想推出加法奇偶、生长窗口 $`N(\log N)^c`$（$`c<1`$）控制与 $`\lVert T_N\rVert_2=o(\log^2 N)`$；Yilin Liu 反例排除强速率，三簇合成谱另给出两类正异常值 / Unconditional $`O_\varepsilon(N^{-1+\varepsilon})`$ HS model comparison; GWX ratios imply additive parity, growing windows $`N(\log N)^c`$ ($`c<1`$), and $`\lVert T_N\rVert_2=o(\log^2 N)`$; real and synthetic obstructions bound achievable rates. | Paper + Exact Python |
| **Part III** · Thms. 11.1, 13.1 (§§11–13) | 奇特征一阶矩保留删素数有限修正（在 Euler 序列上绝对均值仍小）并给出随机与扩模确定性截断；四个 Landau 问题与二幂塔均有 Hardy 实现；Legendre 单侧筛归结至指数 $`[0.87,1]`$ 短因子比较（精确有理下界 $`>0.014018301`$） / Diagonal-free odd first moment with prime-deletion correction and zero-band schemes; Hardy realizations of all four Landau problems and $`2^n`$; one-sided Legendre sieve on $`[0.87,1]`$ with rational margin $`>0.014018301`$. | Paper + Exact Python |
| **Part IV** · Thms. 14.1–16.1 (§§14–16) | 固定奇素数幂 $`q>10^{200}`$ 上无条件证明有限截面 $`M\le 101d/100`$ 的函数域假设 S（$`\ll_q q^{-d/500}`$）；证明截断 Euler 乘积有理模型在全空间破坏衰减（$`\gg_q d`$）；在 $`q=3`$ 给出逐靶短记录幂省、全频均方与至多 $`3^{d/2+o(d)}`$ 例外目标 / Unconditional finite-section Hypothesis S ($`\ll_q q^{-d/500}`$) through $`M\le 101d/100`$ for fixed odd $`q>10^{200}`$; full-space rational-model disproof ($`\gg_q d`$); fixed $`q=3`$ short records, mean-square bounds, and $`\le 3^{d/2+o(d)}`$ exceptional targets. | Paper + Exact Python |
| **Part V** · Thms. 17.1–20.1 (§§17–20) | 双位点外幂读出配对数 $`g\log 2`$；任意特征 $`p`$ 代数闭域上的通信下界 $`f_0\gg(\log t/t)^3`$；目标 Dirichlet 级数 $`\mathcal R(w)`$ 由非零 $`\zeta`$ 零点留数推出双向振荡 $`\limsup\sqrt N\lambda_{\max}^+(\pm T_N)>0`$；无条件证得秩零 Li–Liu–Zhai 假设 1.1、$`\lvert\mathrm{Sha}(E)\rvert\ll_\varepsilon N^{1/2+\varepsilon}`$、Frey 二次扭双边界（$`X\ge N^{1+\delta}`$）及 $`D_n-\sigma Z_n=1+o(1)`$ / Two-site exterior power $`g\log 2`$; char-$`p`$ communication bound $`f_0\gg(\log t/t)^3`$; target Dirichlet series giving $`\limsup\sqrt N\lambda_{\max}^+(\pm T_N)>0`$; unconditional rank-0 LLZ Hypothesis 1.1, $`\lvert\mathrm{Sha}(E)\rvert\ll_\varepsilon N^{1/2+\varepsilon}`$, Frey-twist two-sided bounds ($`X\ge N^{1+\delta}`$), and $`D_n-\sigma Z_n=1+o(1)`$. | Paper + Exact Python |

**适用范围 / Scope.** 截断零点统计量的逐靶正性与整数逐靶强哥德巴赫猜想仍为开放问题；各项平均与特征域估计均不直接给出每个固定大偶数的素数对正下界。文中将已证 Dirichlet GRH、Dedekind ERH、有效 abc（`383`）、椭圆曲线 BSD / 零点与 Tate 猜想（`386`）及精确 BSD（`Result 002`）作为外部定理输入；Gou–Wang–Xu 比值猜想仅用于第二部显式标明的条件推论。Lean 4.36.0 形式化覆盖第一部（`§2–§7`）的 98 条定理及 6 道条件归约接口，第二至五部尚未形式化。

Pointwise positivity of the truncated zero statistic and integer binary Goldbach remain open; none of the average or polynomial-ring estimates yields a positive prime-pair lower bound at every large even integer. The paper takes proved Dirichlet GRH, Dedekind ERH, effective abc (`383`), elliptic BSD / RH and Tate (`386`), and exact BSD (`Result 002`) as external theorem inputs; the Gou–Wang–Xu ratios conjecture is used only where explicitly stated in Part II. Lean 4.36.0 formalization covers Part I (`§2–§7`, 98 audited theorems and 6 conditional interfaces); Parts II–V are not yet formalized.

## 研究背景与证明方法 / Context and proof method

出发点为 Li 与 Liu 的 [A conditional proof of the Goldbach conjecture](https://hexagonmath.org/pdf/2612.01076v1)（山东大学预印本 1514）、续稿 *Equations in primes and parity violation in physics*（山东大学预印本 2233），以及 Li–Liu–Zhai（山东大学预印本 1525），结合 [Dirichlet GRH 及其核验记录](https://math.mit.edu/~drew/erh/) 与上述已证算术输入。五部架构如下：

- **第一部（移带与中央谱，`§2–§7`）**：沿 $`a\in[1/8,1/2), b=1/2`$ 移动条带并取权 $`W(s)=N^a(1+s)^{-m}`$，先逐块扣除算术对角再对 GRH 局部显式公式与初等 Selberg 上筛取小、配 Schur 检验得 $`\mathcal Q\lVert T_{N,W}\rVert\ll_{\phi,m} S\ell`$；由 $`u\equiv 1+N\pmod{2N}`$ 构造免对角双导子算子 $`T_N^{\mathrm{2cond}}`$；用极点秩一积分、小圆 Cauchy 导数与全支撑分布确立 Beta 算子的单射、迹类与锐利 Schatten 阶；经 $`H_0^1(I)`$ 等价范数与二分秩二矩形证明中央压缩 $`\lVert C T_N C\rVert_1\ll S`$ 与锐利差异转移 $`O(d(1+\log(V/d)))`$；由 $`\Lambda=\mu*\log`$ 剥离 $`d\le N^{1/3}`$ 得迹误差 $`O_\delta(N^{-1/6+\delta})`$；用法向微分 $`\mathcal E=1+u\partial_u+v\partial_v`$ 消去同高零点对，建立单侧截断零点判据与 $`N=2^k`$ 有限修正差。
- **第二部（比值与谱异常值，`§8–§10`）**：在复数移位域上无条件比较 CFZ 与 Li–Liu 两套主项模型的 Hilbert–Schmidt 差至 $`O_\varepsilon(N^{-1+\varepsilon})`$；分离条件于 Gou–Wang–Xu 比值猜想的加法奇偶、生长窗 $`N(\log N)^c`$ 与 $`\lVert T_N\rVert_2=o(\log^2 N)`$ 推论；并用 Yilin Liu 真实反例与三簇合成谱界定速率障碍。
- **第三部（一阶矩与素数窗，`§11–§13`）**：建立去对角的奇特征一阶矩与删素数有限修正、随机分带与扩模确定性截断，将四个 Landau 问题与 $`2^n`$ 塔实现为 Hardy 空间矩阵元，并将 Legendre 素数问题归结到指数 $`[0.87,1]`$ 上的单侧短因子有理比较。
- **第四部（多项式目标，`§14–§16`）**：结合 Sawin 命题 8.16 与 Gorodetsky–Hayes 特征和估计，对固定奇 $`q>10^{200}`$ 无条件建立截断深度 $`M\le 101d/100`$ 的函数域假设 S；以截断 Euler 乘积构造全空间无衰减有理反例；并对固定 $`q=3`$ 给出短记录逐靶幂省、全频均方与 $`\le 3^{d/2+o(d)}`$ 例外目标界。
- **第五部（算术张量与目标平均，`§17–§20`）**：在算术张量几何附录 B 上计算保留双位点的计分外幂，用 Gröbner / 零点定理将 Tate 推论 2.14 通信下界延拓至任意特征 $`p`$ 代数闭域；对目标 $`N`$ 构造 Dirichlet 级数 $`\mathcal R(w)`$，由极点相消与非零 $`\zeta`$ 零点留数证明双向谱振荡；最终由精确 BSD 与有效 abc 推出秩零 Li–Liu–Zhai 假设 1.1、$`\lvert\mathrm{Sha}(E)\rvert\ll_\varepsilon N^{1/2+\varepsilon}`$、Frey 二次扭双边界及 $`D_n-\sigma Z_n=1+o(1)`$。

Starting from Li and Liu's [A conditional proof of the Goldbach conjecture](https://hexagonmath.org/pdf/2612.01076v1) (Shandong University 1514), *Equations in primes and parity violation in physics* (2233), and Li–Liu–Zhai (1525), together with [Dirichlet GRH](https://math.mit.edu/~drew/erh/) and the cited arithmetic theorems, the five parts develop: (I) shifted-strip diagonal subtraction, two-conductor differences, sharp Beta spectra, central compression and discrepancy transfer, $`Y=N^{1/3}`$ short-divisor peeling, and normal-derivative zero thresholds; (II) unconditional $`O_\varepsilon(N^{-1+\varepsilon})`$ model comparison, conditional GWX ratios consequences, and real/synthetic spectral obstructions; (III) diagonal-free first moments, Landau and $`2^n`$ Hardy realizations, and a one-sided Legendre sieve on $`[0.87,1]`$; (IV) unconditional finite-section Hypothesis S for fixed odd $`q>10^{200}`$ ($`M\le 101d/100`$), a full-space Euler-truncation counterexample, and fixed-$`q=3`$ short-record, mean-square, and exceptional-set bounds; and (V) two-site arithmetic exterior powers, arbitrary-field char-$`p`$ communication lower bounds, target Dirichlet series oscillations, and unconditional rank-0 LLZ Hypothesis 1.1 / Frey-twist Sha bounds.

## 构建与核验 / Build and verification

### 论文与确定性有限核验 / Paper and exact finite checks

论文给出全部五部的解析证明。两份核验脚本均完全使用 Python 3 标准库与精确整数/有理运算编写（零浮点、零除法运算符节点、零第三方包），分别覆盖第一部（103 个偶数导子统计、179,508 中央格、4,836 形式对数反射、筛恒等式、差异矩阵与有限门槛）及第二至五部（Euler 有理恒等式、一阶矩有限修正、Legendre 短侧精确有理下界 $`>0.014018301`$、有限域有理模型与 $`q=3`$ 有限矩阵检验、外幂计分与 Mersenne/Fermat 简单素因子校验），均不验证渐近估计或外部定理。独立隔离运行均与存档日志逐字节一致：

Both verification scripts use only the Python 3 standard library with exact integer and rational arithmetic (zero floating-point constants, zero true-division AST nodes, zero external packages). They verify finite identities, enumerations, and rational inequalities across Part I and Parts II–V respectively, without verifying asymptotic estimates or external theorems. Independent isolated runs match the archived logs byte-for-byte:

```sh
python3 -I -B scripts/verify.py | cmp - scripts/verify.log
python3 -I -B scripts/verify_parts2to5.py | cmp - scripts/verify_parts2to5.log
shasum -a 256 scripts/verify.log scripts/verify_parts2to5.log
(cd paper && for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1; done)
```

- `scripts/verify.log` SHA-256：`2dcd29e5c1d78a570a63c2a9e7ac47c22bfb439fa44fd56cfeb6d807b959d678`
- `scripts/verify_parts2to5.log` SHA-256：`659434e35d78ed982bd98a192977ef04bb104a333d7c8c5f61728ca59d0e97b9`

### Lean 4.36.0 · 第一部形式化与社区任务 / Part I Lean formalization (P+L)

[库入口 / Library](lean/LiLiuOperatorCorollaries.lean) · [条件组装 / Assembly](lean/LiLiuOperatorCorollaries/MainAssembly.lean) · [六个接口 / Inputs](lean/LiLiuOperatorCorollaries/CommunityInterfaces.lean) · [公理审计 / Audit](scripts/lean_verify.log) · [社区任务 / Tasks](community_tasks/MANIFEST.md)

Lean 4.36.0 已核验第一部（`§2–§7`）的 **98 条定理**，包含六节核心推导与条件合取 `all_six_corollaries`；字符降阶计数、七组导子差、交错原子逆矩阵与特征向量、Möbius 除数分拆、法向微分和七类边缘分布反例均已形式化。六个独立纯 Mathlib 社区任务每题基础分 **480**，均待解。第二至五部尚未形式化。

Lean 4.36.0 checks **98 theorems** covering Part I (`§2–§7`), including the six conditional reductions in `all_six_corollaries`. The table below separates proved steps from the analytic data still required; each of the six standalone `www.goldbach.tech` templates has a 480-point base. Parts II–V are not formalized here.

| 节 / Section | 核心推导 / Checked reduction | 所需输入 / Required analytic data |
| --- | --- | --- |
| [§2](lean/LiLiuOperatorCorollaries/ShiftedStripEnvelope.lean) | Scale invariance, crossover, log derivative, optimized bound and width comparison | Hardy Riesz bounds, Mellin identities, local explicit-formula and sieve block bounds, Schur and trace transfer |
| [§3](lean/LiLiuOperatorCorollaries/TwoConductorCharacters.lean) | [Raw family kernel](lean/LiLiuOperatorCorollaries/FamilyKernel.lean), central reflection, mean conductor gap and restriction bound | Identify the model averages by odd orthogonality, realize the restriction by adjunction and transfer the Fourier norm ratio |
| [§4](lean/LiLiuOperatorCorollaries/BetaSpectrumAndDiscrepancy.lean) | Beta reflection, parity forms, injectivity reduction and singular-value interpolation | Self-adjointness, singular values and summable trace bounds on both strips, original operator upper bound, left-block lower bounds, full-support detection and totality |
| [§5](lean/LiLiuOperatorCorollaries/BetaSpectrumAndDiscrepancy.lean) | Rank-two rectangles, Hilbert–Schmidt estimate, dyadic budget and alternating-atom spectrum | Sobolev isomorphism and inverse bounds, sieve mass, atomic compression, continuous kernel, level and remainder estimates and trace transfer |
| [§6](lean/LiLiuOperatorCorollaries/ShortDivisorPeeling.lean) | Divisor split, reflected products, Euler factors, optimal exponent and conditional trace error | GRH progression and RH Möbius moment bounds, partial summation and convolution in `PeelTransfer`, nonunit, power, short prime and centering errors, growth and trace transfer in `PeelTraceConclusion` |
| [§7](lean/LiLiuOperatorCorollaries/DirectionalThresholdAndBarriers.lean) | Signed threshold, radial Euler identity, bare sum separation, perturbation count and parity barriers | Convergent trivial-zero expansion and positive test data, explicit-formula error, three truncation tails, Weyl comparison, atom bounds and a unit eigenvector for the top value |

宽度等式给出临界值，阈值判据两侧均用不等式。原始族差是两个奇投影之差的两倍。七类例子逐项非负的是两张联合分布表。截断统计量的正性仍是判据的前提。

Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（Lean 4.36.0）。核心库 10 文件、零错误、零警告、零 `sorry`/`admit`/`native_decide`/`Float`/自定义公理；[VerifyAll](lean/LiLiuOperatorCorollaries/VerifyAll.lean) 逐名审计全部 98 条定理，公理严格限于 `[propext, Classical.choice, Quot.sound]`（`scripts/lean_verify.log` SHA-256：`ee64b9cbb54317f3a7c94c0d1a1cc927f7a8b084b1462d9ba52109ef9a2fb1fd`）。六份独立模板仅 `import Mathlib` 且无 `open`，各含一条预期的证明占位警告。

```sh
lake build LiLiuOperatorCorollaries LiLiuOperatorCorollaries.VerifyAll
lake env lean lean/LiLiuOperatorCorollaries/VerifyAll.lean > lean_verify.log
cmp lean_verify.log scripts/lean_verify.log
for task in community_tasks/Task0*.lean; do lake env lean "$task" || exit 1; done
```

## 提交与贡献 / Contributions and milestones

| 时间 / Time (UTC+08:00) | 作者 / Author | 事件与证据 / Event and evidence |
| --- | --- | --- |
| 2026-12-25 22:26 | OurGoldbachProofs | 第一部首发：18 页 PDF、中文推导与纯标准库精确回放（`scripts/verify.log`） |
| 2026-12-25 22:50 | OurGoldbachProofs | 第一部升级为 `P+L`：Lean 4.36.0 核心库 10 文件 / 98 条定理零公理审计（[lean_verify.log](scripts/lean_verify.log)）与 6 道 480 分纯 Mathlib 社区任务（[MANIFEST.md](community_tasks/MANIFEST.md)） |
| 2026-12-25 22:57 | OurGoldbachProofs | 原地合入第二至五部：33 页零警告零溢出框五部合稿（[paper/main.pdf](paper/main.pdf)）、完整五部中文推导（[MANUSCRIPT.md](MANUSCRIPT.md)）与零浮点双回放（[verify_parts2to5.log](scripts/verify_parts2to5.log)） |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (33 pp.)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助整理证明、形式化、编辑与编写核验程序。 / AI assisted with proof organization, Lean formalization, editing, and finite checks.

```bibtex
@unpublished{OurGoldbachProofs2026LiLiu,
  author = {{OurGoldbachProofs}},
  title = {Corollaries on the {Li--Liu} Operator},
  year = {2026},
  month = dec,
  note = {Unreviewed preprint (5 parts; Part I formalized in Lean 4.36.0), anon-manuscript/20-li-liu-operator-corollaries}
}
```
