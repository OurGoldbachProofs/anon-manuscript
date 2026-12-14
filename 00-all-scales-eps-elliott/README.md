# 一致定量二元 Elliott 相关与全尺度 EPS 渐近式 / Uniform Quantitative Binary Elliott and All-Scales EPS Asymptotics

**验证与优先权**　项目记录显示八项接口于北京时间 2026-12-11 15:50 完成。[21 个定理的独立构建和公理检查](https://github.com/OurGoldbachProofs/anon-manuscript/actions/runs/49242188202)于 12 月 14 日 16:38 通过。21 是审计入口数。下文列出 OpenAI 007 等上游输入，尚未确认哪些加强结论具有全球优先权。

**数学影响力自评 · 菲尔兹奖级影响潜力（定量二元 Elliott）与四大刊级潜力（全尺度 EPS）**　定量二元相关估计可用于随尺度改变的位移和粗数限制。全尺度局部律进一步控制素因子计数在指定取值上的频率。两项评级取决于相对已有结果的新增范围。 此分档仅供选题参考，不代表获奖、录用或同行评议结论。

**先复现主定理**　[21 项定理原文](lean/AllScalesEPSElliott/UnconditionalMain.lean) 覆盖定量二元相关、粗数限制、全尺度局部极限、符号模式与移动位移等结论。另设[社区任务独立工程](CommunityTasks/README.md)，与主证明分开构建、分开审计。主定理无需下载或构建该子工程。

The primary audit checks 21 unconditional declarations. The separate community package is optional. For the wider library audit, run `lake env lean lean/AllScalesEPSElliott/VerifyAll.lean` after building.

<a id="verification"></a>
## 形式化证明与任务记录 / Verification and tasks

| 范围 | 证据 | 核验结论 |
|---|---|---|
| 一致定量二元 Elliott | [联合估计与对称形式](lean/AllScalesEPSElliott/UnconditionalMain.lean#L25-L52) | 两个定理均列入主工程审计。参数范围和非拟态条件见声明。 |
| 全尺度局部律与 EPS | [局部极限及三个相等事件](lean/AllScalesEPSElliott/UnconditionalMain.lean#L122-L159) | 对所有充分大的实数 X，计重或不计重的相邻素因子计数差均对所有整数 m 一致成立。约数个数相等事件另有专门定理。 |
| 主工程 | [审计清单](Audit.lean) · [验证脚本](check.py) · [构建日志](https://github.com/OurGoldbachProofs/anon-manuscript/actions/runs/49242188202) | 提交 `1257027d` 完成 19,006 项构建作业，输出 `PASS: 21 declarations`。21 项均通过 Lean 三条标准公理的白名单检查。 |
| 社区拆分任务 | [18 项任务与源码哈希](CommunityTasks/TASKS.md) · [独立复现说明](CommunityTasks/README.md) | 2026 年 12 月 14 日逐项查询，18 项均为 `proved`。独立工程收录 17 项。[有限剩余类律](https://www.goldbach.tech/api/v1/tasks/L-erdos-eps-oai007-finite-residue-law)缺少单独入口副本。主工程直接使用随仓证明，无需构建该子工程。 |

The main CI run verified 21 Lean declarations, including binary Elliott and the all-scales local limit theorem. The task platform separately records 18 accepted tasks. The optional standalone package contains 17 of their entry files. These counts refer to different checks and should not be added together.

### 从干净检出复现 · Reproduce

安装 [elan](https://github.com/leanprover/elan) 和 Python 3.9+。以下命令从仓库外开始，已检出时可从对应目录的 `lean --version` 开始。

```sh
git clone https://github.com/OurGoldbachProofs/anon-manuscript.git
cd anon-manuscript/00-all-scales-eps-elliott
lean --version
lake exe cache get
lake build
python3 check.py
```

预期 Lean 4.36.0。沿用 [依赖锁](lake-manifest.json)，无需 `lake update`。缓存只用于 Mathlib 等依赖。Windows 可用 `python check.py`。内存紧张时先设置 `LEAN_NUM_THREADS=1`，失败后保留 `.lake` 重跑即可。

[check.py](check.py) 运行 `lake env lean Audit.lean`，逐一匹配 [Audit.lean](Audit.lean) 的 `#check` 与 `#print axioms`。成功时末行应为 `PASS: 21 declarations`。公理仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。漏项、额外公理或 Lean 报错都会导致非零退出。请查看[本项目独立构建日志](https://github.com/OurGoldbachProofs/anon-manuscript/actions/workflows/elliott.yml)，以相应提交的运行结果为准。上游验收不等同于本次重新构建通过。

[论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [参考文献 / References](paper/refs.bib) · [主定理 / Theorems](lean/AllScalesEPSElliott/UnconditionalMain.lean) · [公理审计 / Audit](lean/AllScalesEPSElliott/VerifyAll.lean)

**00 · P+L**　本文从二元乘性相关的统一衰减推出相邻整数的素因子计数规律。全尺度指每个充分大的实数尺度均成立，无需剔除例外尺度。01–07 分别探索不同的函数、区间与算术结构。

Uniform decay of binary multiplicative correlations yields local laws for prime-factor counts at consecutive integers. All scales means every sufficiently large real scale, with no exceptional sequence. Papers 01–07 explore other functions, intervals and arithmetic settings.

## 主要结果 / Main results

### 1. 一致定量二元 Elliott / Uniform quantitative binary Elliott

对任意两个模长至多 1 的乘性函数、实数 $`X\ge3`$ 和任意剩余类，设 $`M_*`$ 为下式的最小拟似距离平方。第一函数决定尺度，第二函数无需距离条件。

For any two 1-bounded multiplicative functions, real $`X\ge3`$ and any residue class, only the first function enters the distance. Write

```math
M_*=\inf_{\substack{q\le(\log(2X^2))^{1/125},\ \chi\bmod q\\ \lvert t\rvert\le X^2}}
\mathbb D(f_1,\chi n^{it};X/2)^2,\qquad L=\min((\log X)^{1/A},e^{M_*/40}).
```

存在绝对常数 $`A\ge1000,\lambda_0>0`$。当 $`1\le h\le L^{1/100}`$ 时，以下估计对所有正模数成立。固定正位移与模数时，归一化界的常数可依赖二者。

There are absolute constants $`A\ge1000,\lambda_0>0`$. For $`1\le h\le L^{1/100}`$ the first bound holds for every positive modulus. For fixed positive shift and modulus the normalized estimate also holds with a constant depending on both.

```math
S=\sum_{\substack{1\le n\le X\\n\equiv b\pmod l}} f_1(n)f_2(n+h),
\qquad \frac{\lvert S\rvert}{X}\ll L^{-\lambda_0},
\qquad \frac{l\lvert S\rvert}{X}\ll L^{-\lambda_0/2}\quad(l\le L^{\lambda_0/4}).
```

[推论 / Corollaries](lean/AllScalesEPSElliott/Stage2Elliott/Corollaries.lean) 包括大相关逆定理、近全长区间界、Liouville 或 Möbius 对任意有界乘性函数的衰减及第一阶段高频界。[双粗数定理](lean/AllScalesEPSElliott/Stage2Elliott/RoughNumberElliott.lean) 允许筛限超出任意固定对数幂。

The corollaries include an inverse theorem, near-full interval estimates, Liouville or Möbius cancellation against any 1-bounded multiplicative function and Stage 1 high-frequency decay. On the twin restriction $`P^-(n),P^-(n+h)>z`$, the cutoff can grow super-polynomially in log X. For $`2\le z\le\exp((\log X)^{c_z})`$, $`h\le(\log X)^{\theta_h}`$ and $`l\le(\log X)^{\theta_l}`$, the restricted Liouville and Möbius sums satisfy $`l(\log z)^2\lvert S_{\rm rough}\rvert/X\ll(\log X)^{-c}`$（各指数为正常数 / all exponents positive）.

### 2. 全尺度 Erdős–Pomerance–Sárközy 渐近式与一致局部极限定理 / All-scales EPS asymptotics and uniform LLT

令 $`U=\log\log X`$。对 $`F\in\{\Omega,\omega\}`$，差值局部极限定理对所有整数 $`m`$ 一致成立。取零得到相等计数，除数函数的主项另乘奇部相等概率。

With $`U=\log\log X`$, the difference law is uniform in every integer $`m`$ for both prime-factor counts. Setting $`m=0`$ gives equality. For the divisor function the leading term includes the probability of odd-part agreement.

```math
\begin{aligned}
X^{-1}\#\{1\le n\le X:F(n+1)-F(n)=m\}
&=\frac{e^{-m^2/(4U)}}{2\sqrt{\pi U}}+O(U^{-5/8}),\\
X^{-1}\#\{1\le n\le X:\tau(n+1)=\tau(n)\}
&=\frac{c_\tau}{2\sqrt{\pi U}}+O(U^{-5/8}),\quad 0<c_\tau<1.
\end{aligned}
```

### 3. 全尺度双点应用 / All-scales two-point sweep

| [应用](lean/AllScalesEPSElliott/Applications/) | Results and scope |
| --- | --- |
| 对称第二阶段允许任一侧满足距离条件，涵盖前缀和近全长区间。 | Symmetric Stage 2 places non-pretentiousness on either factor on prefixes and near-full intervals. |
| 在受限对数幂范围内移动位移及模数，素因子计数的四种组合模 $`(q_1,q_2)`$ 联合等分布。Liouville 和 Möbius 的四种符号对分别具有右列主项。 | For shifts and AP moduli within small powers of log X, all four prime-count pairs equidistribute modulo fixed $`(q_1,q_2)`$. Each sign pair has main term $`1/4`$ for Liouville and $`\delta_{\mathrm{sqf}}(h;l,b)/4`$ for Möbius. |
| 任意固定 $`k\ge2`$、正位移及固定等差数列上有 Piltz 除数相等渐近式。 | For fixed $`k\ge2,h,l\ge1,b\in\mathbb Z`$, the AP frequency of $`d_k(n)=d_k(n+h)`$ is $`c_{d_k}(h;l,b)/(2\sqrt{\pi U})+O(U^{-5/8})`$. |
| 固定等差数列上，差值局部极限定理对 ω 允许移动位移，对 Ω 取固定位移。 | On fixed APs the difference LLT holds uniformly in $`m`$ with error $`O(U^{-5/8})`$ for $`\omega`$ with $`1\le h\le e^{c_h\sqrt U}`$ and $`\Omega`$ with fixed positive shift. |
| 相邻整数的二维联合 Erdős–Kac 局部极限定理覆盖全部四种组合和整数点。 | For $`(F_1,F_2)\in\{\Omega,\omega\}^2`$, the frequency at $`(k_1,k_2)`$ for $`(F_1(n),F_2(n+1))`$ is $`G_U^{(2)}(k_1,k_2)+O(U^{-9/8})`$ uniformly on $`\mathbb Z^2`$. |

### 4. 五个零输入必要性反例 / Five zero-input necessity counterexamples

[前四例](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCounterexamples.lean) 分别用 Legendre 完整移位和、素数连乘模数、质量为零的素数带及位移为 11 的回返路径，检验导子范围、模数上限、自适应分带和素数与位移互素的作用。[第五例](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCRT.lean) 用中国剩余定理使无位移限制时的相关达到 1。

A complete shifted Legendre sum tests conductor growth. A primorial progression tests the modulus cap. A dead band defeats fixed band selection, and a returning walk at shift 11 tests prime-shift coprimality. Finally, CRT gives correlation 1 at any prescribed length if shifts are unrestricted.

## 研究背景与证明方法 / Context and proof method

相较于论文所引 Andreevski 的例外尺度结果，二维局部极限覆盖所有充分大尺度。证明先用初等均值界处理大幅度亏损，再自适应选择素数带，通过截断填充和有向图谱估计得到高频衰减。低频筛法与傅里叶反演给出局部概率。

The joint LLT removes the exceptional scales in the comparison with Andreevski cited in the paper. Elementary mean bounds handle large amplitude defects. Adaptive prime bands, truncated padding and directed spectral estimates yield high-frequency decay. Low-frequency sieving and Fourier inversion recover local probabilities.

### 文献接口审计 / Literature interface audit

[LiteratureInputs.lean](lean/AllScalesEPSElliott/LiteratureInputs.lean) 中 8/8 项均已在纯 Mathlib 中证明。All eight interfaces are discharged in pure Mathlib.

| # | 接口 / Interface | 形式证明 / Formal proof | 文献背景 / Background |
|---|---|---|---|
| 1 | `MertensInput` | [`Community/MertensBridge.lean`](lean/AllScalesEPSElliott/Community/MertensBridge.lean) (`proved_mertens_input`, via `AnalyticNumberTheory.PrimeDistribution.Chebyshev`) | Mertens' Theorem (1874), *J. Reine Angew. Math.* 78, 46–62. |
| 2 | `ModFiveThetaInput` | [`Community/AntBridge/ModFiveThetaBridge.lean`](lean/AllScalesEPSElliott/Community/AntBridge/ModFiveThetaBridge.lean) (`proved_mod_five_theta_input`, unconditional Siegel–Walfisz) | PNT mod 5: $`\theta(x; 5, a) = \frac{x}{4} + O(xe^{-c\sqrt{\log x}})`$, Koukoulopoulos (2019), Thm. 12.1. |
| 3 | `ClassicalPNTPrimeSumInput` | [`Community/ClassicalPNTPrimeSumProof.lean`](lean/AllScalesEPSElliott/Community/ClassicalPNTPrimeSumProof.lean) (`proved_classical_pnt_prime_sum_input`, Abel partial summation) | Classical PNT intermediate-height prime sum on $`(\exp((\log X)^{1/2}), X/2]`$. |
| 4 | `FundamentalSieveLemmaInput` | [`Community/FundamentalSieveBridge.lean`](lean/AllScalesEPSElliott/Community/FundamentalSieveBridge.lean) (`proved_fundamental_sieve_input`, via `KcOmegaFundamentalSieve`) | 2D Fundamental Lemma of Sieve Theory, Friedlander–Iwaniec (2010), Thm. 6.12. |
| 5 | `SmoothNumberTailInput` | [`Community/SmoothNumberTailProof.lean`](lean/AllScalesEPSElliott/Community/SmoothNumberTailProof.lean) (`proved_smooth_number_tail_input`, via Rankin domination + `CanfieldErdosPomerance1983SmoothNumbersUniform`) | Rankin / de Bruijn (1951) & Canfield–Erdős–Pomerance (1983) smooth-part tail. |
| 6 | `ColemanVKPrimeSumInput` | [`Community/AntBridge/ColemanVK_ZeroFree.lean`](lean/AllScalesEPSElliott/Community/AntBridge/ColemanVK_ZeroFree.lean), [`ColemanVK_TwistedPsi.lean`](lean/AllScalesEPSElliott/Community/AntBridge/ColemanVK_TwistedPsi.lean), [`ColemanVKBridge.lean`](lean/AllScalesEPSElliott/Community/AntBridge/ColemanVKBridge.lean) (`proved_coleman_vk_input`, conductor-uniform Dirichlet $`L`$-function VK zero-free region + Perron contour shift) | Vinogradov–Korobov / Coleman twisted prime sum (1990), Thm. 2 + Siegel's theorem. |
| 7 | `MRTShortExponentialInput` | [`Community/MrtFullBridge.lean`](lean/AllScalesEPSElliott/Community/MrtFullBridge.lean) (`proved_mrt_short_exp_input`, via `Conjectures.Erdos.EpsMrtShortExponential`, 57 pure-Mathlib files) | MRT short exponential sums, Matomäki–Radziwiłł–Tao (2015 / `arXiv:1503.05121v3`), Thm. 1.7. |
| 8 | `OpenAI007WordwiseTraceAndCutInput` (G1 + G2 + G3) | [`Community/Oai007CutAndSiteBridge.lean`](lean/AllScalesEPSElliott/Community/Oai007CutAndSiteBridge.lean) & [`Community/Oai007FullBridge.lean`](lean/AllScalesEPSElliott/Community/Oai007FullBridge.lean) (`proved_oai007_input`, via `EpsOai007WordwiseTrace` [36 files], `EpsOai007DeletedEnvelope` [6 files], and `EpsOai007TruncatedSiteWeight`) | Full unphased moving-parameter nonbacktracking graph engine (`openai/math` `231fff3d` & Appendix A). |

### 标准符号表 / Standard symbol table

| 符号 / Symbol | 含义 / Meaning | Lean 4 |
|---|---|---|
| $`\omega(n), \Omega(n), \tau(n)`$ | Distinct / total prime factors; divisor count | `omega`, `bigOmega`, `tau` |
| $`n_{\le w}, n_{>w}`$ | $`w`$-smooth and $`w`$-rough parts of $`n`$ | `smoothPart w n`, `roughPart w n` |
| $`\mathbf{1}_{>z}(n), f_{>z}(n)`$ | $`z`$-rough indicator ($`P^-(n) > z`$) and $`z`$-rough restriction | `roughIndicator z n`, `roughRestrict z f` |
| $`\mathbb{D}(f,g;Z)^2`$ | $`\sum_{p \le Z}(1 - \operatorname{Re}(f(p)\overline{g(p)}))/p`$ | `squaredDistance f g Z` |
| $`M_*(f; X)`$ | Infimal pretentious distance ($`q \le (\log(2X^2))^{1/125}`$, $`\lvert t\rvert \le X^2`$, cutoff $`X/2`$) | `elliottMStar f X` |
| $`L_{A,\kappa}(f; X)`$ | $`\min((\log X)^{1/A}, \exp(\kappa M_*(f; X)))`$ | `elliottScaleL A κ f X` |
| $`\Delta_f(X)`$ | Amplitude defect $`\sum_{p \le X}(1 - \lvert f(p)\rvert)/p`$ | `amplitudeDefect f X` |
| $`\operatorname{sgn}_0(z)`$ | $`0`$ if $`z=0`$, else $`z/\lvert z\rvert`$ | `sgn0 z` |
| $`Q_C`$ | Truncated padding $`\{L^{100} < p \le e^L : p \not\equiv 1 \pmod 5\}`$ | `Stage2Graph.Data.Q` |
| $`S, V_*, S^e, V_*^e, S_0^e`$ | Untilted and effective Euler/bin masses | `Data.S`, `Data.V`, `effectiveBinMass` |
| $`c_\tau \in (0, 1)`$ | Odd-part agreement probability for $`\tau(n)=\tau(n+1)`$ | `cTau` |
| $`d_k(n)`$ | $`k`$-fold Piltz divisor function $`\prod_{p^e \parallel n} \binom{e+k-1}{k-1}`$ | `piltzDivisor k n` |
| $`c_{d_k}, c_{d_k}(h; l, b)`$ | $`k`$-core agreement probabilities for $`d_k(n)=d_k(n+h)`$ | `cPiltz k`, `cPiltzShiftAP` |
| $`\delta_{\mathrm{sqf}}(h; l, b)`$ | Simultaneous squarefree pair density for $`(n, n+h)`$ in AP | `sqfPairDensity h l b` |
| $`G_U^{(2)}(k_1, k_2)`$ | 2D Gaussian density $`\exp(-((k_1-U)^2+(k_2-U)^2)/(2U))/(2\pi U)`$ | `gaussian2D U k₁ k₂` |

## 构建与核验 / Build and verification

源提交 `c0eb4c8` 记录了完整的 Lean 4.36.0 编译与公理审计。377 个库模块共 270,185 行，另有 `VerifyAll.lean`，合计 378 个 Lean 文件。`UnconditionalMain.lean` 给出 21 个零输入无条件主定理。全部 2,360 次审计仅涉及下列允许公理，无未完成证明或自定义公理。本次整合只比对源码并做静态检查，Python 仅核对有限算例。

Source revision `c0eb4c8` records the complete Lean 4.36.0 build and audit. The self-contained development has 377 library modules (270,185 lines) plus `VerifyAll.lean`, totaling 378 Lean files. `UnconditionalMain.lean` contains 21 zero-input unconditional headline theorems. The audit reports 0 `sorry`, 0 custom axioms and 2,360 checks using only subsets of `{propext, Classical.choice, Quot.sound}`. This import checks source identity and hygiene. Python probes cover finite examples only.

### 独立核验 / Independent verification

从本目录的独立工作副本运行，第一阶段需要 NumPy，第二阶段只用标准库。Run from a separate working copy of this folder with NumPy for Stage 1 and the standard library for Stage 2.

```bash
lake build
lake env lean lean/AllScalesEPSElliott/VerifyAll.lean
python3 -B scripts/verify_stage1_math.py
python3 -I -B scripts/verify_stage2_redteam.py
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

### 目录结构 / Repository structure

```text
00-all-scales-eps-elliott/
├── README.md
├── lean-toolchain
├── lakefile.toml
├── lake-manifest.json
├── paper/
│   ├── main.tex
│   ├── refs.bib
│   └── main.pdf
├── lean/
│   ├── AllScalesEPSElliott.lean
│   ├── AllScalesEPSElliott/  (207 library modules + VerifyAll.lean)
│   │   └── Community/GoldbachProofs/  (includes ATTRIBUTION.md)
│   └── Vendor/
│       ├── AnalyticNumberTheory/  (76 modules, LICENSE, ATTRIBUTION.md)
│       └── GoldbachProofs/  (93 modules, LICENSE, ATTRIBUTION.md)
└── scripts/
    ├── verify_stage1_math.py
    └── verify_stage2_redteam.py
```

## 提交与贡献 / Contributions and milestones

| 时间 / Time (UTC+8) | 贡献者 / Contributor | 事件 / Milestone |
| --- | --- | --- |
| 2026-12-11 15:50 | OurGoldbachProofs | 源提交 `c0eb4c84dda75f7c2baaa7927cfa5b72f695a960` 完成八项接口证明 / Source revision closing all eight interfaces |
| 2026-12-13 14:02 | OurGoldbachProofs | 整合为 00 并重编预印本 / Imported as tool 00 and rebuilt the preprint |

### 上游致谢 / Upstream acknowledgments

感谢两项 Apache-2.0 项目的贡献者。We thank the contributors of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) for sieve, smooth-number, graph and short-sum modules and [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean) for prime distribution and L-function modules. Both use Apache-2.0.

[筛法与图估计 / Community](lean/AllScalesEPSElliott/Community/GoldbachProofs/ATTRIBUTION.md) · [GoldbachProofs](lean/Vendor/GoldbachProofs/ATTRIBUTION.md) · [AnalyticNumberTheory](lean/Vendor/AnalyticNumberTheory/ATTRIBUTION.md)

## 论文、引用与许可证 / Paper, citation, and license

[28 页预印本 / 28-page preprint](paper/main.pdf) · [源码 / Source](paper/main.tex) · [文献库 / Bibliography](paper/refs.bib) · [Apache-2.0](../LICENSE)

```bibtex
@misc{OurGoldbachProofs2026Elliott,
  author = {OurGoldbachProofs},
  title = {Uniform Quantitative Binary Elliott Correlations and Unconditional All-Scales {Erdős--Pomerance--Sárközy} Asymptotics},
  year = {2026},
  url = {https://github.com/OurGoldbachProofs/anon-manuscript/tree/main/00-all-scales-eps-elliott}
}
```
