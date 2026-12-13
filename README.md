# 数论工具与形式化归约 / Number Theory Tools and Formal Reductions

[![Flagships](https://img.shields.io/badge/Flagship_tools-12-blue)](#主要结果--main-results)
[![Intermediate](https://img.shields.io/badge/Archived_Lean_lemmas-3-teal)](intermediate-lemmas/)
[![Standard](https://img.shields.io/badge/Standard-math--repository--standard-blue)](https://github.com/OurGoldbachProofs/math-repository-standard)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

[OurGoldbachProofs](https://github.com/OurGoldbachProofs) 收录 **12 项主要工具（00–07、11–14）**和 **3 项[归档中间引理](intermediate-lemmas/)（08–10）**，共 15 项。核心基础 [00-all-scales-eps-elliott/](00-all-scales-eps-elliott/) 提供预印本 PDF 与完整的 Lean 4.36.0 纯 Mathlib 形式化。01–07 与 12–14 沿不同方向拓展，附纸笔手稿、论文及确定性核验记录。11 形式化了由筛法与不可区分性假设推出素数对结论的归约。

The **12 flagship tools (00–07, 11–14)** and **3 archived intermediate lemmas (08–10)** make 15 tools. [00-all-scales-eps-elliott/](00-all-scales-eps-elliott/) is the formally verified foundation, with a preprint PDF and complete Lean 4.36.0 formalization in pure Mathlib. Papers 01–07 and 12–14 extend the collection along distinct axes, with derivation notebooks and deterministic checks. Tool 11 formalizes a reduction from sieve and indistinguishability hypotheses to prime-pair results.

## 量级与影响力自评汇总 / Magnitude & Impact Self-Assessment

评分依据各稿相对所引工作的增量、证明难度和推论范围。分数是作者判断，不代表同行评议、历史优先权或实际引用影响。

Scores reflect the authors’ assessment of the advance over cited work, proof depth and reach of consequences. They do not measure peer review, priority or citation impact.

| Tier | 分数 / Score | 标尺 / Calibration |
| --- | --- | --- |
| S / S- | 9.4–10.0 / 9.0–9.3 | S 表示解决独立的标志性猜想（如 13）；S- 表示攻克数十年级核心开放问题族或建立全新基础方法并推出标志性推论。数学量级与 Lean 形式化相互独立，形式化状态单独见 Evidence 列（P / L / P+L） / S resolves a standalone landmark conjecture (e.g., 13). S- resolves a major decades-old open problem family or establishes a new foundational method yielding landmark corollaries; mathematical tier is independent of Lean formalization, tracked separately in Evidence (P / L / P+L). |
| A+ / A | 8.5–8.9 / 7.5–8.4 | 主要独立定理或跨领域方法，按推论覆盖面区分 / Major theorem or cross-area method, graded by reach |
| A- / B+ | 7.2–7.4 / 6.5–7.1 | 有独立用途的伴随稿或技术方法 / Strong companion paper or reusable technique |
| B | 6.0–6.4 | 适用范围较窄的独立结果 / Standalone result with narrow scope |
| B- / C | 5.0–5.9 / 4.0–4.9 | 中间结构引理、局部恒等式或反例 / Structural lemma, local identity or counterexample |

**证据 / Evidence**　P 表示纸面证明稿与有限确定性核验，未经独立同行评议或 Lean 形式化。L 表示子目录记载的 Lean 4.36.0 编译与公理审计。 P+L 表示完整预印本、全量 Lean 4.36.0 形式化与公理审计。

P denotes a manuscript with finite deterministic checks, pending independent peer review and formalization. L denotes a recorded Lean 4.36.0 build and axiom audit. P+L combines a full preprint with complete Lean 4.36.0 formalization and an axiom audit.

| 工具 / Tool | Tier | 评分 / Score | 证据 / Evidence | 依据 / Rationale |
| --- | --- | ---: | --- | --- |
| [00](00-all-scales-eps-elliott/) | S- | 9.1 / 10 | P+L | 一致定量二元 Elliott 与全尺度 Erdős–Pomerance–Sárközy，含超多项式粗数范围、二维联合局部极限定理与符号对 / Uniform quantitative binary Elliott and all-scales EPS (Ω, ω, τ, dₖ), super-polynomial rough cutoff, 2D joint LLT and sign patterns. 21 个零输入定理 / 21 zero-input Lean 4.36.0 theorems, 377 library modules, 270,185 lines, 8/8 interfaces discharged, 0 sorry, 0 custom axioms. |
| [01](01-gl2-automorphic-elliott/) | A | 8.2 / 10 | P | 移位卷积与筛法给出匹配指数，联合局部律限于几乎所有移位 / Sieve and shifted convolution match the exponent. The full joint law covers almost all shifts. |
| [02](02-quasipolynomial-us-multiplicative/) | A+ | 8.6 / 10 | P | 定量逆定理与显式减模适用于一般一有界乘性函数，支持多类构型 / Quantitative inversion and explicit subtraction apply across patterns for general 1-bounded multiplicative functions. |
| [03](03-polylog-short-interval-elliott/) | B+ | 7.0 / 10 | P | 直接局部化扩大移动参数短窗范围，反例限制统一节省 / Direct localization extends moving short windows. Counterexamples limit uniform savings. |
| [04](04-numberfield-kubilius-and-2d-mrt/) | A- | 7.4 / 10 | P | 数域耦合给出上界，二维短盒估计为 05 提供输入 / Number-field coupling gives upper bounds. Gaussian short-box analysis supplies 05. |
| [05](05-gaussian-two-point-elliott/) | A+ | 8.5 / 10 | P | 结合 04 与复平面路径分析，从圆盘相关推出联合局部律和符号密度 / Planar path analysis with 04 yields disk correlations, joint local laws and sign densities. |
| [06](06-rankin-selberg-square-elliott/) | A | 8.1 / 10 | P | 重做短变量估计以替换平方权，双形式渐近限于非 CM 固定移位 / Refined short-variable estimates enable square-weight replacement and fixed-shift asymptotics for two non-CM forms. |
| [07](07-nonlinear-polynomial-multiplicative-llt/) | A | 8.0 / 10 | P | 反例划定全局替换边界，联合局部律覆盖两类多项式族 / A counterexample pinpoints the replacement threshold. Two polynomial families admit joint local laws. |
| [11](11-rci-hardness-implies-goldbach-and-hl/) | A | 7.5 / 10 | L | 命中数守恒统一多种素数对归约，关键筛界和区分优势界仍为假设 / Hit conservation unifies prime-pair reductions. Sieve and advantage bounds remain hypotheses. |
| [12](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/) | S- | 9.2 / 10 | P | Fouvry–Iwaniec 素数与任意类数正定对角二元二次型 $`p = c_1\ell^2 + c_2 m^2`$ 的首个正幂 Bombieri–Vinogradov 定理（一致至 $`1/8`$，固定剩余类可分解模数推至 $`3/22`$），并证得单底 Artin 原根、移位与 Goldbach $`P_6`$、$`P^+(p+a) > p^{0.34367}`$、移位 Titchmarsh 双侧界与 Erdős–Kac / Kubilius 律 / First positive-power Bombieri–Vinogradov theorem for Fouvry–Iwaniec primes and all positive diagonal binary forms of arbitrary class number (uniformly below $`1/8`$, pushed below $`3/22`$ on factored moduli), yielding single-base Artin primitive roots, shifted and Goldbach $`P_6`$ almost-primes, $`P^+(p+a) > p^{0.34367}`$, two-sided Titchmarsh bounds, and shifted Erdős–Kac / Kubilius laws. |
| [13](13-general-skolem-decidability-and-positivity/) | S | 9.5 / 10 | P | 直接从已证有效截断 Vojta（`383 Theorem A`）独立证得一般 Skolem 问题（1934）判定与代数域有效 Skolem–Mahler–Lech（任意有限阶、允许重根与零根，无需局部整体或 $`p`$-进 Schanuel），含剔除内部吹起例外因子的对数 Gauss 映射大性、Segre 逐位接触与 $`M_{\mathrm{comp}} = 0`$ 高度呈示；并证得每个固定阶 $`k`$ 的确定性多项式时间 $`\mathsf{P}`$ 算法（Newton–Hensel Jordan–Chevalley 分裂 + Sturm 隔离）及主单根代数递推 Positivity / Ultimate Positivity 判定 / Independent self-contained proof of General Skolem decidability (1934) and effective Skolem–Mahler–Lech over $`\overline{\mathbb{Q}}`$ (all orders, repeated and zero roots) from proved `383 Theorem A` alone, via interior-omitting log-Gauss bigness, Segre contact, and $`M_{\mathrm{comp}} = 0`$, plus deterministic polynomial time ($`\mathsf{P}`$) for every fixed order $`k`$ and decidability of Positivity / Ultimate Positivity for dominant-simple algebraic LRS. |
| [14](14-non-cm-elliptic-artin-and-sharp-points/) | S- | 9.1 / 10 | P | 在已证 Dedekind ERH（`384`, `cor:short`）下建立非 CM 椭圆曲线 Artin 猜想四项递进结果：非正规 Borel 商直线子域给出全部秩 $`r \ge 7`$ 完整幂余项渐近（$`\kappa_r = (r-6)/(6r+4)`$，$`\kappa_7 = 1/46`$，无需一般 AHC）；秩 $`r = 6`$ 精确变分极值与 15 次 Laguerre Cohn–Elkies Sturm 证书（$`15.016910 < m_6 < 15.293571`$，收紧判据 $`11.82\%`$）；双显式曲线 $`E, E'_6`$ 的 13 点单点生成定理；以及精确有理 DP 证明 $`E`$ 上任意 17 参数单点生成（压降 `169 -> 17`）并以 16 点壁垒证其锐利 / Non-CM Elliptic Artin under proved Dedekind ERH (`384`, `cor:short`): full power-saving asymptotic for all $`r \ge 7`$ ($`\kappa_r = (r-6)/(6r+4)`$) without AHC, exact 6D variational & degree-15 Laguerre Cohn–Elkies criterion for $`r = 6`$ ($`15.016910 < m_6 < 15.293571`$, $`11.82\%`$ tighter), explicit 13-point theorem on both $`E`$ and $`E'_6`$, and sharp arbitrary 17-point theorem on $`E`$ (`169 -> 17`) with an explicit 16-point barrier. |
| [归档 / Archive 08](intermediate-lemmas/08-walsh-dirichlet-two-unitary-dichotomy/) | C | 4.5 / 10 | L | 字符正交性确定单一顶层张量的两种重排 / Orthogonality determines two cuts of one top-shell tensor. |
| [归档 / Archive 09](intermediate-lemmas/09-char3-resultant-collapse-and-cartier-vanishing/) | B- | 5.0 / 10 | L | 结式降维与反例区分两种次数约定 / Resultant reduction and a counterexample separate two degree conventions. |
| [归档 / Archive 10](intermediate-lemmas/10-char3-top-reciprocity-and-kloosterman-collapse/) | B- | 5.5 / 10 | L | 留数互反连接局部和与有限 Poisson 求和，受顶次条件限制 / Residue reciprocity links local sums to finite Poisson summation in the top-degree case. |

## 主要结果 / Main results

### 第一部分：主要独立工具手稿与核心定理 (`00–07`, `11–14`) / Part I: Major Flagship Tools (`00–07`, `11–14`)

| 编号与目录 / Folder | 核心工具定理 / Core Tool Theorem | 范围与主要假设 / Scope & Assumptions | 产物与证据状态 / Artifacts & Status |
| --- | --- | --- | --- |
| [00-all-scales-eps-elliott/](00-all-scales-eps-elliott/) | 一致定量二元 Elliott、双粗数估计及全尺度 EPS，涵盖 Ω、ω、τ、Piltz 除数、二维联合局部极限与符号对 / Uniform quantitative binary Elliott, twin-rough estimates and all-scales EPS for Ω, ω, τ and Piltz divisors, joint 2D local limits and sign pairs | 无条件，Elliott 允许受限移动位移和模数，Piltz 等值取固定等差数列与位移 / Unconditional, with bounded moving shifts and moduli for Elliott and fixed progressions and shifts for Piltz equality | P+L · [README](00-all-scales-eps-elliott/README.md) · [PDF](00-all-scales-eps-elliott/paper/main.pdf) · [Lean 4.36.0](00-all-scales-eps-elliott/lean/AllScalesEPSElliott/UnconditionalMain.lean) · [scripts](00-all-scales-eps-elliott/scripts/) |
| [`01-gl2-automorphic-elliott/`](01-gl2-automorphic-elliott/) | **$`\mathrm{GL}(2)`$ 自守-乘性最优双点 Elliott 与联合 Sato–Tate × Erdős–Kac LLT**：$`\lvert S(g)\rvert \ll (X/\ell)L^{a-2+\eta}`$（非 CM 省 $`1.15117`$ 次、CM 省 $`1.36338`$ 次，带匹配下界 $`\gg_\phi XL^{a-2}/y^2`$）；几乎所有移位完整 $`(\theta_p,\Omega(p+h))`$ 联合 LLT（误差 $`O_\phi(y^{-3/4})`$）与固定移位截断版 | 任意固定级与特征的全纯新形式（权 $`\ge 2`$，含 CM），$`0<\lvert h\rvert\le X`$，$`1\le\ell\le L^B`$（含非互素类），任意 $`I\subset[1,X]`$，任意 $`\lvert g\rvert\le d_C`$；定理 A 不依赖 Hughes 预印本，固定移位锐度与 B-比较用 Hughes 定理 7 | [README](01-gl2-automorphic-elliott/README.md) · [纸笔手稿](01-gl2-automorphic-elliott/MANUSCRIPT.md) · [PDF (20 pp)](01-gl2-automorphic-elliott/paper/main.pdf) · [脚本](01-gl2-automorphic-elliott/scripts/verify.py)（纸面证明 + 259,920 对 Hecke 校验） |
| [`02-quasipolynomial-us-multiplicative/`](02-quasipolynomial-us-multiplicative/) | **任意 1-有界乘性函数的拟多项式高阶 $`U^s`$/Nilsequence 正交与显式减模**：$`\lVert f\rVert_{U^s[X]}\ll_s \exp(-c_s m_0^{1/E_s})`$；显式光滑×粗糙减模 $`\lVert f-f_{\mathrm{pret}}\rVert_{U^s[X]}\ll_s\exp(-c_s L^{1/E_s})`$；7 条推论含 $`k`$-AP 上 $`k`$ 维联合 Erdős–Kac LLT（$`O_k(L^{-1/3})`$）与和积模式；短窗反例 $`f_X(n)=n^{2iX^2}`$ 否决 $`H\le CX^{1-2/s}`$ | 固定 $`s\ge 2`$，任意互素乘性 $`\lvert f\rvert\le 1`$（可随尺度变），有效常数、无紧致性；依赖 LSS 定理 1.2、Teräväinen `2610.03707v2` 命题 5.2、Leng 定理 4 与 GHS 定理 1.5 | [README](02-quasipolynomial-us-multiplicative/README.md) · [纸笔手稿](02-quasipolynomial-us-multiplicative/MANUSCRIPT.md) · [PDF (23 pp)](02-quasipolynomial-us-multiplicative/paper/main.pdf) · [脚本](02-quasipolynomial-us-multiplicative/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`03-polylog-short-interval-elliott/`](03-polylog-short-interval-elliott/) | **任意多对数短区间与移动参数的直接局部化双点 Elliott**：对所有 $`H\ge X/L^D`$、$`1\le\lvert h\rvert,\ell\le L^B`$，单/双侧 M 型给出 $`\lvert C_I\rvert\ll L^{-r/2+\varepsilon}`$ 与精细幅度界 $`L^{o(1)}e^{-W_1-W_2}`$；严格证伪一般 $`f_1`$ 的统一整次界并给出短窗混合下界 $`\gg_D U/L`$ | 任意固定 $`B,D>0`$，$`I\subset[X,2X]`$，允许非互素类；依赖 Lichtman `2611.28392v1` / Hughes `2612.15815v1` 引理框架，常数因 Siegel–Walfisz 无效；附面向 [00-all-scales-eps-elliott](00-all-scales-eps-elliott/) 的未编译 Lean 4.36 蓝图 | [README](03-polylog-short-interval-elliott/README.md) · [纸笔手稿](03-polylog-short-interval-elliott/MANUSCRIPT.md) · [PDF (29 pp)](03-polylog-short-interval-elliott/paper/main.pdf) · [脚本](03-polylog-short-interval-elliott/scripts/verify.py)（纸面证明 + 7 组确定性检查） |
| [`04-numberfield-kubilius-and-2d-mrt/`](04-numberfield-kubilius-and-2d-mrt/) | **全数域移动 AP 双点 Kubilius 耦合、全尺度 EPS 上界与高斯二维短盒 MRT**：$`\mathcal{O}_K`$ 双点赋值全变差 $`O_{K,\mathcal{B}}(\ell^{-10})`$；全数域完整 EPS 上界 $`O(U^{-1/2}), O(U^{-1})`$；高斯二维短盒估计 $`\mathcal{E}\ll_B L^{-0.91}`$（覆盖零频与一般加法相位，对 $`\lambda_{\mathbb{Z}[i]},\mu_{\mathbb{Z}[i]}`$ 任意 $`D\to\infty`$ 给 $`o(1)`$）；二维 Bessel 剪切律 | 固定数域 $`K`$ 与 Minkowski Lipschitz 域 $`\mathcal{B}`$，$`N\mathfrak{a}\le X^{1/4}`$；二维短盒在明确非拟态距离条件及 $`\exp(L^{0.99})\le D\le X`$ 下成立；一般固定移位高斯双点 Elliott 闭合见伴随稿 `05` | [README](04-numberfield-kubilius-and-2d-mrt/README.md) · [纸笔手稿](04-numberfield-kubilius-and-2d-mrt/MANUSCRIPT.md) · [PDF (24 pp)](04-numberfield-kubilius-and-2d-mrt/paper/main.pdf) · [脚本](04-numberfield-kubilius-and-2d-mrt/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`05-gaussian-two-point-elliott/`](05-gaussian-two-point-elliott/) | **高斯整数 $`\mathbb{Z}[i]`$ 普通圆盘双点 Elliott 完整闭合与全尺度 EPS / 2D 联合 LLT**：任意剩余类与移动位移 $`N\eta\le L^{1/100}`$ 下的定量二点界 $`\lvert F(X)\rvert\ll L^{-b}`$（仅要求第一函数与相容 Hecke 角色远离，第二函数无距离假设）；全尺度完整计数差值 LLT（$`O(U^{-5/8})`$）、2D 联合 LLT（$`O(U^{-9/8})`$）、$`\tau(z)=\tau(z+1)`$ 渐近，以及 Liouville（$`1/4`$）与 Möbius（$`C_{\mathrm{sf}}/4`$）各四符号密度 | 依赖伴随稿 `04` 定理 1.1、1.3 与引理 5.1；允许移动位移与非互素余类；完整计数与符号在位移 $`1`$、模 $`1`$ 及所有充分大实尺度一致成立 | [README](05-gaussian-two-point-elliott/README.md) · [纸笔手稿](05-gaussian-two-point-elliott/MANUSCRIPT.md) · [PDF (28 pp)](05-gaussian-two-point-elliott/paper/main.pdf) · [脚本](05-gaussian-two-point-elliott/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`06-rankin-selberg-square-elliott/`](06-rankin-selberg-square-elliott/) | **非 CM Rankin–Selberg 平方权 $`F_\phi(n)=\lvert\lambda_\phi(n)\rvert^2`$ 固定移位模型替换、双新形式移位渐近与 $`\mathrm{Ad}\,\phi`$ 相关性**：$`\sum_{n\le X}(F_\phi(n)-M_{F,w}(n))g(n+h)\ll XL^{\rho-1-\delta+\eta}`$（$`\delta=(1-3\sqrt3/(2\pi))/50\approx 0.00346`$）；**无条件固定移位双平方渐近** $`\sum F_\phi(n)F_\psi(n+h)`$（覆盖 Walsh `2610.40439v2` §1.2.4 非 CM 情形）；$`F_\phi`$-加权 $`\Omega(n+h)`$ 一致局部高斯律；$`\mathrm{Ad}\,\phi`$ 任意移动 AP 界与满级 $`\mathrm{GL}(3)`$ 均方界；含级 27 CM 模 3 反例与 Saito–Kurokawa 反例 | 任意级、特征、权 $`\ge 2`$ 非 CM 全纯新形式 $`\phi`$，固定 $`h\ne 0`$；基于 Hughes v1 引理框架将短变量尺度重做至 $`M,N\ge\frac12\exp(L^{0.98})`$，配合 Thorner 伴随 PNT 与 Khale 无零区 | [README](06-rankin-selberg-square-elliott/README.md) · [纸笔手稿](06-rankin-selberg-square-elliott/MANUSCRIPT.md) · [PDF (27 pp)](06-rankin-selberg-square-elliott/paper/main.pdf) · [脚本](06-rankin-selberg-square-elliott/scripts/verify.py)（纸面证明 + 50,000 项 $`\Delta`$ 卷积与 30,000 组分解校验） |
| [`07-nonlinear-polynomial-multiplicative-llt/`](07-nonlinear-polynomial-multiplicative-llt/) | **非线性多项式位移 $`\{x+P_i(y)\}`$ 的满尺度槽位精确二分法、全局替换与 $`(k+1)`$ 维联合 Erdős–Kac LLT**：满尺度槽拟多项式界 $`e^{-cm_0^{1/E_s}}`$ 与任意多槽同时全局替换（并证明短差槽 $`n^{\pm i(\log X)^2}`$ 精确反例，故全槽全局替换当且仅当 $`\mathbf{P}\in\mathcal{F}`$）；互异次数族 $`\mathcal{D}`$ 全槽纯指数界 $`e^{-c_*m}`$ 与任意步权 $`w(y)`$ 兼容；$`\mathcal{D}\cup\mathcal{F}`$ 全格点一致 $`(k+1)`$ 维联合 LLT（$`O_{\mathbf{P}}(L^{-1/3})`$）与全部 $`2^{k+1}`$ 种 Liouville 符号模式 | 任意固定零常数项互异整系数多项式族 $`\mathbf{P}`$，支持负位移（条件于全正域 $`V`$）；$`\mathcal{D}`$ 族独立于 `02`，$`\mathcal{F}`$ 族调用伴随稿 `02` 定理 A/C 与推论 2；混合同次族（如 $`0,y^3,y^3+y^2,y^3+2y^2+y`$）显式列为开放情形 | [README](07-nonlinear-polynomial-multiplicative-llt/README.md) · [纸笔手稿](07-nonlinear-polynomial-multiplicative-llt/MANUSCRIPT.md) · [PDF (22 pp)](07-nonlinear-polynomial-multiplicative-llt/paper/main.pdf) · [脚本](07-nonlinear-polynomial-multiplicative-llt/scripts/verify.py)（纸面证明 + 31,600,000 对全枚举核验） |
| [`11-rci-hardness-implies-goldbach-and-hl/`](11-rci-hardness-implies-goldbach-and-hl/) | **粗糙合数不可区分性 / Rough-composite indistinguishability** | 给定相应筛界和测试区分优势界，推出 Goldbach 分拆与无限多固定移位素数对。另需双侧误差控制才能推出 Hardy–Littlewood 族极限 $`\rho \to 1`$ | [README](11-rci-hardness-implies-goldbach-and-hl/README.md) · [Lean 4.36.0](11-rci-hardness-implies-goldbach-and-hl/lean/VerifyAll.lean) |
| [`12-fouvry-iwaniec-bombieri-vinogradov-and-artin/`](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/) | **Fouvry–Iwaniec 素数与任意类数对角二元二次型的 Bombieri–Vinogradov 定理（一致 $`\theta < 1/8`$，可分解模数 $`\theta < 3/22`$）及单底 Artin 原根与五项推论**：对所有正定对角型 $`c_1 u^2 + c_2 v^2`$（任意 $`h(-4D) \ge 1`$）证得带 $`\sup_{0 \le y \le x}`$ 与 $`\tau(q)^C`$ 的一致 $`\theta < 1/8`$；对 Fouvry–Iwaniec 素数与公共剩余类 $`a \in \mathbb{Z}`$ 在可分解/良可分模数与正比例因子区间推进至 $`\theta < 3/22`$；证得每个 $`\lvert b \rvert \neq \square`$（含 $`b = 2`$）的单底 Artin 原根下界 $`\gg_b X/(\log X)^2`$、移位与 Goldbach $`P_6`$（$`\ge 5.27\,\mathfrak{S}X_{\mathcal{A}}/L`$）、$`P^+(p+a) > p^{0.34367}`$、移位 Titchmarsh $`\Theta(X/\log X)`$ `[0.25, 8.6061]`/`[0.25934, 8.591]` 及移位 Erdős–Kac CLT + 锐利 Kubilius 全变差 | 任意固定互素正定对角型 $`c_1 u^2 + c_2 v^2`$（对 $`u^2 + D v^2`$ 在 $`D \le (\log x)^{E_0}`$ 上一致），$`0 \le \theta < 1/8`$ 及可分解模数 $`1/8 \le \theta < 3/22`$（严格开区间）；使用已证 Dirichlet GRH、已证 Dedekind ERH、经典 Hecke $`L`$ 函数理论与有限域 Weil 界；非单位类主项显式置零 | [README](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/README.md) · [纸笔手稿](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/MANUSCRIPT.md) · [PDF (32 pp)](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/paper/main.pdf) · [脚本](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/scripts/verify.py)（纸面证明 + `moark` 6 模块确定性回放） |
| [`13-general-skolem-decidability-and-positivity/`](13-general-skolem-decidability-and-positivity/) | **一般 Skolem 判定（1934）、有效 Skolem–Mahler–Lech、固定阶确定性多项式时间 $`\mathsf{P}`$ 与主单根正性判定**：任意有限阶、任意代数系数与初值（含重根与零根）的完整零集 $`E \cup \bigcup_\nu (b_\nu + L_\nu \mathbb{N}_0)`$ 停机算法；剔除内部例外因子 $`E_{\mathrm{int}}`$ 的对数 Gauss 映射大性、Segre 图逐位接触 `(3)`、$`M_{\mathrm{comp}} = 0`$ 高度呈示 `(8)` 与闭式停止界 `(14)`；统一有界次非退化高度界 `(15)` 与每个固定阶 $`k`$ 整数 LRS 的确定性 $`\mathsf{P}`$ 算法（Newton–Hensel Jordan–Chevalley 分裂 + Sturm 隔离）；双向/同时/高次多项式指数方程与主单根实代数 LRS 的 Positivity & Ultimate Positivity 判定 | 唯一核心算术输入为已证有效截断 Vojta（`383 Theorem A`, OpenAI Dec 2026），无需局部整体原理、$`p`$-进 Schanuel 或 12 月 7 日任何未证声明（公开透明区分 Alpöge 12 月 7 日 41 份 `sorry` 声明包）；一般重根正性壁垒 $`n(1 - \cos n\theta) + c \sin n\theta`$ 与可变阶复杂度明确列为开放边界 | [README](13-general-skolem-decidability-and-positivity/README.md) · [纸笔手稿](13-general-skolem-decidability-and-positivity/MANUSCRIPT.md) · [PDF (13 pp)](13-general-skolem-decidability-and-positivity/paper/main.pdf) · [脚本](13-general-skolem-decidability-and-positivity/scripts/verify.py)（纸面证明 + `moark` 5 模块纯标准库双回放） |
| [`14-non-cm-elliptic-artin-and-sharp-points/`](14-non-cm-elliptic-artin-and-sharp-points/) | **非 CM 椭圆曲线 Artin 猜想：$`r \ge 7`$ 完整幂余项渐近、$`r = 6`$ 最优六维 Cohn–Elkies 判据、双曲线显式 13 点与锐利 17 点定理**：非正规 Borel 商直线子域证明全部 $`r \ge 7`$ 的 $`\pi_{E,\Gamma}(X) = D_\Gamma \operatorname{Li}(X) + O(X^{1 - \kappa_r + \varepsilon})`$（$`\kappa_r = (r-6)/(6r+4)`$, $`\kappa_7 = 1/46`$）与指标紧性；$`r = 6`$ 证明 $`A_* = 1/(4\sqrt{3})`$ 精确最优及六维 Epstein 变分极值 $`15.016910 < m_6 < 15.293571`$（15 次 Laguerre Sturm 证书 + $`E_6`$ 壳计数，收紧 $`C(R)`$ 达 $`11.82\%`$）；在 Rubinstein 曲线 $`E`$ 与 $`E'_6`$ 上由 5 次族 $`t = 6, 12, \ldots, 78`$ 证得显式 13 点单点生成（$`d_{13} = 0.2661848 > 0.263`$）；在 $`E`$ 上由精确有理 DP 证得任意 17 参数单点生成（$`d_{17} = 0.2287758 > 0.225`$）并以 16 点壁垒（$`0.2212190 < 0.2215 < C_*`$）证其锐利 | 任意非 CM $`E/\mathbb{Q}`$ 与自由子群 $`\Gamma \subset E(\mathbb{Q})`$；直接使用已证 Dedekind ERH（`384`, `ERH/main.tex` `cor:short`），无需一般 AHC；一般 $`r \le 6`$ 临界窗 `(11.1)`、单点正下密度与确定胜出点明确列为开放边界 | [README](14-non-cm-elliptic-artin-and-sharp-points/README.md) · [纸笔手稿](14-non-cm-elliptic-artin-and-sharp-points/MANUSCRIPT.md) · [PDF (21 pp)](14-non-cm-elliptic-artin-and-sharp-points/paper/main.pdf) · [脚本](14-non-cm-elliptic-artin-and-sharp-points/scripts/verify.py)（纸面证明 + 纯标准库证书 + $`p \le 2\times 10^6`$ 普查） |

### 第二部分：归档中间引理 (`intermediate-lemmas/08–10`) / Part II: Consolidated Intermediate Lemmas (`intermediate-lemmas/08–10`)

[`intermediate-lemmas/`](intermediate-lemmas/) · **Lean 4.36.0** · 186 个审计声明 / audited declarations · Walsh–Dirichlet 重排、特征 3 结式与有限域互反 / Walsh–Dirichlet reshaping, characteristic-three resultants and finite-field reciprocity

---

## 研究背景与证明方法 / Context and proof method

十二项主要工具的证明思路 / Proof strategies for the twelve flagship tools

0. **整数双点基础 / Integer two-point foundation (00)**　自适应素数分带与图谱估计控制高频，再结合低频筛法和傅里叶反演得到局部极限。01–07 分别拓展函数类、尺度、数域及构型，证据范围各自独立。Adaptive prime bands and graph spectral estimates control high frequencies. Low-frequency sieving and Fourier inversion yield local limits. Papers 01–07 vary the functions, scales, number fields and configurations, each with its own evidence.
1. **自守形式维度 (`01`)**：超越 Jiang–Lü（*IMRN* 2024）满级无 AP 的 $`L^{-1}`$ 界，借助勘误后的 Harcos 移位卷积与二维上界筛，在任意固定级/特征与移动等差数列上达到匹配下界的最优指数 $`L^{a-2+\eta}`$，并建立非 CM 形式的几乎所有移位联合 Sato–Tate × Erdős–Kac LLT。
2. **高阶非交换傅里叶维度 (`02`)**：将 Teräväinen（`2610.03707v2`，针对素数 $`\Lambda`$）的非交换四角 Type-II 逆定理与自适应素数带 Ramaré 分解结合，把此前纯定性的高阶乘性一致性（MRTTZ / Frantzikinakis–Host）升级为全区间有效拟多项式界与显式减模定理，同时以 $`n^{2iX^2}`$ 刻画短窗时间截断壁垒。
3. **短区间与移动参数局部化维度 (`03`)**：突破前缀相减的 $`X/L^{1-\varepsilon}`$ 天花板，通过直接局部化重审 Lichtman（`2611.28392v1`）与 Hughes（`2612.15815v1`）的行列式-圆法引擎并引入加权偶数阶 Bonferroni 筛，将有效窗口延拓至任意 $`H\ge X/L^D`$ 与移动 $`\lvert h\rvert,\ell\le L^B`$。
4. **数域与二维短盒调和分析维度 (`04`)**：在任意固定数域 $`\mathcal{O}_K`$ 建立移动理想 AP 双点 Kubilius 全变差耦合与全尺度 EPS 上界；在高斯整数 $`\mathbb{Z}[i]`$ 上证明精确二维 Bessel 剪切律，并给出覆盖零频与一般加法相位的二维短盒 MRT 估计 $`\mathcal{E}\ll_B L^{-0.91}`$。
5. **高斯整数完整双点 Elliott 与局部极限维度 (`05`)**：将伴随稿 `04` 的二维短盒 MRT 与复平面素元向量行走的图谱转移和极小禁止路径森林编码对接，闭合高斯整数 $`\mathbb{Z}[i]`$ 上普通圆盘双点 Elliott（支持移动位移与非互素类），并推出全尺度完整计数差值 LLT、2D 联合 LLT、$`\tau(z)=\tau(z+1)`$ 及 Liouville/Möbius 四符号密度。
6. **高阶 Rankin–Selberg 平方权与伴随提升维度 (`06`)**：突破素数上 $`\lvert \lambda_\phi(p)\rvert^2`$ 均值为 $`1`$ 的常规相消失效，将 Hughes v1 短变量引擎完整重做至 $`M,N\ge\frac12\exp(L^{0.98})`$ 并结合低高频切换（Thorner 伴随 PNT + Khale 无零区），证明非 CM 新形式平方权对固定移位乘性测试的模型替换，直接给出双新形式固定移位渐近（覆盖 Walsh `2610.40439v2` §1.2.4）与 $`F_\phi`$-加权局部高斯律。
7. **非线性多项式结构与联合 LLT 维度 (`07`)**：刻画非线性多槽构型 $`\{x+P_i(y)\}`$ 中“满尺度槽”与“短差槽”的精确相变（$`n^{\pm i(\log X)^2}`$ 否决一般短差槽全局替换），在互异次数族 $`\mathcal{D}`$ 与全满尺度族 $`\mathcal{F}`$ 上建立任意步权相关界、全局/局部模型替换以及全格点一致 $`(k+1)`$ 维联合 Erdős–Kac LLT。
8. **粗糙合数与素数对 (`11`)** 用有限集命中数守恒把筛界与不可区分性假设转为素数对存在性。双侧误差控制给出 Hardy–Littlewood 归一化比值的极限，另证明奇偶偏差与不交采样的反演公式。
9. **Fouvry–Iwaniec 素数与对角二元二次型的正幂 BV 与单底 Artin 原根 (`12`)**：以物理空间保同余直线平均算子 $`P_{qw}`$（与圆锥掩码严格交换）配等距环面 Parseval 与长/中/短三段几何，结合已证 Dirichlet GRH 与 Dedekind ERH 及任意类数理想类代表，突破 Grimmelt 的对数幂壁垒，建立全一致 $`\theta < 1/8`$；进一步通过引理 G（不完整圆锥 Weil 和 + 中格行切片 + 五方向五列行列式）与有限域圆锥算子跨模直线色散（$`\lVert K_a - J \rVert_{2\to 2} \ll p^{-1/8}`$），在固定剩余类可分解模数上推进至 $`\theta < 3/22`$；再结合射线类 Chebotarev / 平方根窗二维圆锥 Kloosterman 筛与高斯射线类坐标切换，证得单底 Artin 原根、移位与 Goldbach $`P_6`$、$`P^+(p+a) > p^{0.34367}`$、移位 Titchmarsh 双侧界及移位 Erdős–Kac / Kubilius 律。
10. **一般 Skolem 判定、固定阶确定性 $`\mathsf{P}`$ 与主单根正性 (`13`)**：以对数形式 $`\omega_i = d\log(\pi^* t_i)`$ 实现对数 Gauss 映射 $`\gamma : V \dashrightarrow \operatorname{Gr}(d, m-1)`$，借几何泛纤维曲线留数与 Vandermonde 系统从第一性原理证明剔除环面内部例外因子 $`E_{\mathrm{int}}`$ 后 $`B = K_X + D`$ 仍大；配合 Segre 图方程 $`\prod_i Z_{ri} = 0`$ 得逐位精确接触、适配生成列恒等式 $`v_0 \cdots v_{a-2} v_{a-1, j} = u^a s Y_j`$ 实现 $`M_{\mathrm{comp}} = 0`$ 与闭式 Kronecker 停止界，直接从已证 `383 Theorem A` 闭合一般代数 Skolem 判定与有效 SML；再通过 $`\mathbb{Q}`$ 上单次有界次数递归、Newton–Hensel Jordan–Chevalley 分裂与 Sturm 隔离建立每个固定阶 $`k`$ 的确定性 $`\mathsf{P}`$ 算法，并以标记零集 $`D = D_0 + E`$ 的指数下界闭合主单根正性判定。
11. **非 CM 椭圆曲线 Artin 猜想与锐利单点生成 (`14`)**：在非正规 Borel 商直线子域 $`F_\ell = K_\ell^N`$ 上利用精确一次素理想恒等式 $`\pi_{C_\ell} = \pi_{F_\ell}^{(1)}/k - (\ell/\lvert G_\ell \rvert)\pi_{K_\ell}^{(1)}`$ 与已证 Dedekind ERH（`cor:short`），在 $`O(\ell\sqrt{X})`$ 逐模误差内保留可求和主项 $`1/((\ell-1)\ell^r)`$，对全部 $`r \ge 7`$ 证得完整幂余项渐近；对 $`r = 6`$ 结合 Fontaine 有限平坦判别式界、最优 4 步 Weil–Poitou 核（$`A_* = 1/(4\sqrt{3})`$）与六维高斯 Poisson / 15 次 Laguerre Cohn–Elkies Sturm 证书收紧门槛 $`11.82\%`$；再借六维交格界 $`k_i + k_j \le 8`$、区间调节子包络、全饱和证书与精确有理逆向 DP，证得双曲线显式 13 点与 $`E`$ 上锐利 17 点单点生成定理（配 16 点壁垒）。

[归档引理 / Archived lemmas](intermediate-lemmas/) 将字符正交性用于矩阵重排，用 Frobenius 映射区分结式次数约定，并用留数互反化简有限域求和。The archive covers character orthogonality, Frobenius reduction of resultants and residue reciprocity in finite sums.

论文工具 01–07 与 12–14 的文献检索日期与范围见各稿，各子目录 `README.md` 均逐项列明了具体引用版本、检索范围、已解决范围与剩余开放问题，不作绝对历史首创声明。

---

## 构建与核验 / Build and verification

### 程式化仓库验收门 / Programmatic repository acceptance gate
静态验收覆盖根目录 12 项与归档 3 项，共 15 项。The static gate checks all 15 tools across both locations without running Lean or replaying numerical scripts.

[验收脚本](scripts/check_standard.py) 检查双语文档、Lean 源码、论文署名、PDF 页数及临时文件。00 另查工具链、依赖清单和 Python 脚本，01–07 与 12–14 另查手稿及日志摘要。The gate checks documentation, Lean source hygiene and paper artifacts, plus configuration and scripts for 00 and notebook size and log hashes for 01–07 and 12–14.

```bash
python3 scripts/check_standard.py
```

### 各子目录独立复现 / Per-folder reproduction
[00 独立复现 / Independent verification](00-all-scales-eps-elliott/#构建与核验--build-and-verification) · 28 页预印本及完整 Lean 4.36.0 形式化。编译与公理审计记录来自源提交 `c0eb4c8`。The 28-page preprint accompanies a complete Lean 4.36.0 development. Build and audit results refer to source revision `c0eb4c8`.

在 01–07 与 12–14 的任一子目录内均可单独复现脚本回放或重编 PDF（Python 3.12/3.13 + TeX Live `pdflatex` / `latexmk`）：

```bash
python3 -B scripts/verify.py | cmp - scripts/verify.log
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
```

各子目录的验证状态：
- **纸面证明**：全部 10 篇英文论文（01–07 与 12–14，共 239 页 PDF）与 10 份中文纸笔推理手稿均已完成逐行审稿核对与零报错编译；
- **确定性有限核验**：10 份 `scripts/verify.py` 均已在独立进程双回放通过 `cmp`，SHA-256 见各子目录 `README.md`；
- **Lean 4 形式化**：08–11 已在 `moark` 完成 Lean 4.36.0 编译与公理审计，见 [11 远端复现步骤](11-rci-hardness-implies-goldbach-and-hl/#构建与核验--build-and-verification)、[10 远端复现步骤](intermediate-lemmas/10-char3-top-reciprocity-and-kloosterman-collapse/#构建与核验--build-and-verification)、[09 远端复现步骤](intermediate-lemmas/09-char3-resultant-collapse-and-cartier-vanishing/#构建与核验--build-and-verification) 和 [08 远端复现步骤](intermediate-lemmas/08-walsh-dirichlet-two-unitary-dichotomy/#构建与核验--build-and-verification)。根目录脚本只做静态检查。01–07 与 12–14 的 Lean 形式化尚未进行。

---

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 仓库初始化与组织规范接入 | `OurGoldbachProofs`（`AGENTS.md`, `LICENSE`, `scripts/check_standard.py`, GitHub About & Topics） | `2026-12-13 00:30 UTC+8`（`2026-12-12 16:30 UTC`，本地初始化与 GitHub 建仓） |
| 首批 4 篇工具论文、纸笔手稿与核验脚本交付 | `OurGoldbachProofs`（`01`–`04` 全量 96 页 PDF、4 份 `MANUSCRIPT.md`、4 份规范 `README.md` 与 `verify.log`） | `2026-12-13 01:03 UTC+8`（`2026-12-12 17:03 UTC`，并行成稿与验收通过） |
| 第二批 3 篇工具论文、纸笔手稿与核验脚本交付 | `OurGoldbachProofs`（`05`–`07` 新增 77 页 PDF、3 份 `MANUSCRIPT.md`、3 份规范 `README.md` 与 `verify.log`，全仓 7/7 通过 `check_standard.py`） | `2026-12-13 02:15 UTC+8`（`2026-12-12 18:15 UTC`，并行成稿、审稿复核与验收通过） |
| 08–11 形式化交付 / Lean delivery | `OurGoldbachProofs` · Lean 4.36.0 · `VerifyAll.lean`（60、55、71、110 个声明 / declarations） | `2026-12-13 UTC+8` |
| 目录重组与量级自评 / Reorganization and self-assessment | `OurGoldbachProofs` · [08–10](intermediate-lemmas/) 归档，11 保留顶层，更新验收脚本 / Archived 08–10, retained 11 at root and updated the gate | `2026-12-13 UTC+8` |
| [00-all-scales-eps-elliott](00-all-scales-eps-elliott/) 整合 / Consolidation | OurGoldbachProofs · 引入源版本 `c0eb4c8`，重编论文并加入 P+L 验收 / Imported verified sources, rebuilt the paper and added P+L checks | `2026-12-13 14:02 UTC+8` |
| [12-fouvry-iwaniec-bombieri-vinogradov-and-artin](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/) 交付 / Flagship delivery | OurGoldbachProofs · 新增 32 页 PDF、中文纸笔手稿、双语 README 与 `moark` 6 模块确定性回放，全仓 13/13 通过 `check_standard.py` / Added 32-page preprint, Chinese notebook, bilingual README, and 6-module deterministic `moark` replay (13/13 passing) | `2026-12-13 15:50 UTC+8` |
| [13-general-skolem-decidability-and-positivity](13-general-skolem-decidability-and-positivity/) 与 [14-non-cm-elliptic-artin-and-sharp-points](14-non-cm-elliptic-artin-and-sharp-points/) 交付 / Wave 11C flagship delivery | OurGoldbachProofs · 新增 13 页 + 21 页远程零警告编译 PDF、2 份中文纸笔手稿、2 份双语 README 与 `moark` 确定性双回放（含 $`p \le 2\times 10^6`$ 普查），全仓 15/15 通过 `check_standard.py` / Added 13-page and 21-page preprints compiled cleanly on `moark`, 2 Chinese notebooks, 2 bilingual READMEs, and deterministic double replays (15/15 passing) | `2026-12-13 16:53 UTC+8` |

---

## 论文、引用与许可证 / Paper, citation, and license

- 全部新生成论文均统一署名 **OurGoldbachProofs**（`\author{OurGoldbachProofs}`），遵循 [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)。
- 具体单篇 BibTeX 引用见 00–07 与 12–14 的各子目录 `README.md`。
- 本仓库采用 **Apache-2.0** 许可证，详见 [`LICENSE`](LICENSE)。
