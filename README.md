# 中间工具手稿集：无条件解析与乘性数论通用引擎 / Anon Manuscript Collection: Unconditional Analytic and Multiplicative Number Theory Tool Engines

本仓库归档 [OurGoldbachProofs](https://github.com/OurGoldbachProofs) 在解析数论与乘性数论研究中产出的**独立通用中间工具手稿**。完整论文工具（01–07）提供四类产物：遵循 [OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard) 的双语 `README.md`、自包含中文**纸笔推理手稿 `MANUSCRIPT.md`**、以 `OurGoldbachProofs` 署名的英文 AMS LaTeX 论文 `paper/main.tex` 与零报错编译 `paper/main.pdf`，以及零随机性的确定性核验脚本 `scripts/verify.py` 与逐字节回放日志 `scripts/verify.log`。**01–07 的结论均为纸面证明稿与有限数值核验，尚未经独立同行评议或 Lean 4 形式化编译。** 轻量工具 08–11 提供双语说明与经 Lean 4.36.0 编译核验的证明。工具 11 证明带显式假设的归约。

This repository archives standalone, reusable **unconditional analytic and multiplicative number theory tool manuscripts** produced by [OurGoldbachProofs](https://github.com/OurGoldbachProofs). Each full paper tool (01–07) is self-contained and adheres to [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard), providing four artifacts: a bilingual `README.md`, a standalone Chinese pen-and-paper derivation notebook (`MANUSCRIPT.md`), a publication-grade English AMS LaTeX preprint (`paper/main.tex` and compiled `paper/main.pdf`, author `OurGoldbachProofs`), and a deterministic verification script (`scripts/verify.py` and byte-for-byte verified `scripts/verify.log`). **Results in 01–07 are unconditional paper proof manuscripts with finite deterministic numerical checks; they have not yet undergone independent peer review or Lean 4 formal compilation.** Lightweight tools 08–11 include a bilingual README and proofs checked with Lean 4.36.0. Tool 11 proves reductions under explicit hypotheses.

[![Standard](https://img.shields.io/badge/Standard-math--repository--standard-blue)](https://github.com/OurGoldbachProofs/math-repository-standard)
[![Manuscripts](https://img.shields.io/badge/Tools-7%20complete%20manuscripts%20(173%20pp%20PDF)-brightgreen)](#主要结果--main-results)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

---

## 主要结果 / Main results

| 编号与目录 / Folder | 核心工具定理 / Core Tool Theorem | 范围与主要假设 / Scope & Assumptions | 产物与证据状态 / Artifacts & Status |
| --- | --- | --- | --- |
| [`01-gl2-automorphic-elliott/`](01-gl2-automorphic-elliott/) | **$`\mathrm{GL}(2)`$ 自守-乘性最优双点 Elliott 与联合 Sato–Tate × Erdős–Kac LLT**：$`\lvert S(g)\rvert \ll (X/\ell)L^{a-2+\eta}`$（非 CM 省 $`1.15117`$ 次、CM 省 $`1.36338`$ 次，带匹配下界 $`\gg_\phi XL^{a-2}/y^2`$）；几乎所有移位完整 $`(\theta_p,\Omega(p+h))`$ 联合 LLT（误差 $`O_\phi(y^{-3/4})`$）与固定移位截断版 | 任意固定级与特征的全纯新形式（权 $`\ge 2`$，含 CM），$`0<\lvert h\rvert\le X`$，$`1\le\ell\le L^B`$（含非互素类），任意 $`I\subset[1,X]`$，任意 $`\lvert g\rvert\le d_C`$；定理 A 不依赖 Hughes 预印本，固定移位锐度与 B-比较用 Hughes 定理 7 | [README](01-gl2-automorphic-elliott/README.md) · [纸笔手稿](01-gl2-automorphic-elliott/MANUSCRIPT.md) · [PDF (20 pp)](01-gl2-automorphic-elliott/paper/main.pdf) · [脚本](01-gl2-automorphic-elliott/scripts/verify.py)（纸面证明 + 259,920 对 Hecke 校验） |
| [`02-quasipolynomial-us-multiplicative/`](02-quasipolynomial-us-multiplicative/) | **任意 1-有界乘性函数的拟多项式高阶 $`U^s`$/Nilsequence 正交与显式减模**：$`\lVert f\rVert_{U^s[X]}\ll_s \exp(-c_s m_0^{1/E_s})`$；显式光滑×粗糙减模 $`\lVert f-f_{\mathrm{pret}}\rVert_{U^s[X]}\ll_s\exp(-c_s L^{1/E_s})`$；7 条推论含 $`k`$-AP 上 $`k`$ 维联合 Erdős–Kac LLT（$`O_k(L^{-1/3})`$）与和积模式；短窗反例 $`f_X(n)=n^{2iX^2}`$ 否决 $`H\le CX^{1-2/s}`$ | 固定 $`s\ge 2`$，任意互素乘性 $`\lvert f\rvert\le 1`$（可随尺度变），100% 有效常数、无紧致性；依赖 LSS 定理 1.2、Teräväinen `2610.03707v2` 命题 5.2、Leng 定理 4 与 GHS 定理 1.5 | [README](02-quasipolynomial-us-multiplicative/README.md) · [纸笔手稿](02-quasipolynomial-us-multiplicative/MANUSCRIPT.md) · [PDF (23 pp)](02-quasipolynomial-us-multiplicative/paper/main.pdf) · [脚本](02-quasipolynomial-us-multiplicative/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`03-polylog-short-interval-elliott/`](03-polylog-short-interval-elliott/) | **任意多对数短区间与移动参数的直接局部化双点 Elliott**：对所有 $`H\ge X/L^D`$、$`1\le\lvert h\rvert,\ell\le L^B`$，单/双侧 M 型给出 $`\lvert C_I\rvert\ll L^{-r/2+\varepsilon}`$ 与精细幅度界 $`L^{o(1)}e^{-W_1-W_2}`$；严格证伪一般 $`f_1`$ 的统一整次界并给出短窗混合下界 $`\gg_D U/L`$ | 任意固定 $`B,D>0`$，$`I\subset[X,2X]`$，允许非互素类；依赖 Lichtman `2611.28392v1` / Hughes `2612.15815v1` 引理框架，常数因 Siegel–Walfisz 无效；附面向 `all-scales-eps-elliott` 的未编译 Lean 4.36 蓝图 | [README](03-polylog-short-interval-elliott/README.md) · [纸笔手稿](03-polylog-short-interval-elliott/MANUSCRIPT.md) · [PDF (29 pp)](03-polylog-short-interval-elliott/paper/main.pdf) · [脚本](03-polylog-short-interval-elliott/scripts/verify.py)（纸面证明 + 7 组确定性检查） |
| [`04-numberfield-kubilius-and-2d-mrt/`](04-numberfield-kubilius-and-2d-mrt/) | **全数域移动 AP 双点 Kubilius 耦合、全尺度 EPS 上界与高斯二维短盒 MRT**：$`\mathcal{O}_K`$ 双点赋值全变差 $`O_{K,\mathcal{B}}(\ell^{-10})`$；全数域完整 EPS 上界 $`O(U^{-1/2}), O(U^{-1})`$；高斯二维短盒估计 $`\mathcal{E}\ll_B L^{-0.91}`$（覆盖零频与一般加法相位，对 $`\lambda_{\mathbb{Z}[i]},\mu_{\mathbb{Z}[i]}`$ 任意 $`D\to\infty`$ 给 $`o(1)`$）；二维 Bessel 剪切律 | 固定数域 $`K`$ 与 Minkowski Lipschitz 域 $`\mathcal{B}`$，$`N\mathfrak{a}\le X^{1/4}`$；二维短盒在明确非拟态距离条件及 $`\exp(L^{0.99})\le D\le X`$ 下成立；一般固定移位高斯双点 Elliott 闭合见伴随稿 `05` | [README](04-numberfield-kubilius-and-2d-mrt/README.md) · [纸笔手稿](04-numberfield-kubilius-and-2d-mrt/MANUSCRIPT.md) · [PDF (24 pp)](04-numberfield-kubilius-and-2d-mrt/paper/main.pdf) · [脚本](04-numberfield-kubilius-and-2d-mrt/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`05-gaussian-two-point-elliott/`](05-gaussian-two-point-elliott/) | **高斯整数 $`\mathbb{Z}[i]`$ 普通圆盘双点 Elliott 完整闭合与全尺度 EPS / 2D 联合 LLT**：任意剩余类与移动位移 $`N\eta\le L^{1/100}`$ 下的定量二点界 $`\lvert F(X)\rvert\ll L^{-b}`$（仅要求第一函数与相容 Hecke 角色远离，第二函数无距离假设）；全尺度完整计数差值 LLT（$`O(U^{-5/8})`$）、2D 联合 LLT（$`O(U^{-9/8})`$）、$`\tau(z)=\tau(z+1)`$ 渐近，以及 Liouville（$`1/4`$）与 Möbius（$`C_{\mathrm{sf}}/4`$）各四符号密度 | 依赖伴随稿 `04` 定理 1.1、1.3 与引理 5.1；允许移动位移与非互素余类；完整计数与符号在位移 $`1`$、模 $`1`$ 及所有充分大实尺度一致成立 | [README](05-gaussian-two-point-elliott/README.md) · [纸笔手稿](05-gaussian-two-point-elliott/MANUSCRIPT.md) · [PDF (28 pp)](05-gaussian-two-point-elliott/paper/main.pdf) · [脚本](05-gaussian-two-point-elliott/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`06-rankin-selberg-square-elliott/`](06-rankin-selberg-square-elliott/) | **非 CM Rankin–Selberg 平方权 $`F_\phi(n)=\lvert\lambda_\phi(n)\rvert^2`$ 固定移位模型替换、双新形式移位渐近与 $`\mathrm{Ad}\,\phi`$ 相关性**：$`(F_\phi-M_{F,w})g(n+h)\ll XL^{\rho-1-\delta+\eta}`$（$`\delta=(1-3\sqrt3/(2\pi))/50\approx 0.00346`$）；**无条件固定移位双平方渐近** $`\sum F_\phi(n)F_\psi(n+h)`$（覆盖 Walsh `2610.40439v2` §1.2.4 非 CM 情形）；$`F_\phi`$-加权 $`\Omega(n+h)`$ 一致局部高斯律；$`\mathrm{Ad}\,\phi`$ 任意移动 AP 界与满级 $`\mathrm{GL}(3)`$ 均方界；含级 27 CM 模 3 反例与 Saito–Kurokawa 反例 | 任意级、特征、权 $`\ge 2`$ 非 CM 全纯新形式 $`\phi`$，固定 $`h\ne 0`$；基于 Hughes v1 引理框架将短变量尺度重做至 $`M,N\ge\frac12\exp(L^{0.98})`$，配合 Thorner 伴随 PNT 与 Khale 无零区 | [README](06-rankin-selberg-square-elliott/README.md) · [纸笔手稿](06-rankin-selberg-square-elliott/MANUSCRIPT.md) · [PDF (27 pp)](06-rankin-selberg-square-elliott/paper/main.pdf) · [脚本](06-rankin-selberg-square-elliott/scripts/verify.py)（纸面证明 + 50,000 项 $`\Delta`$ 卷积与 30,000 组分解校验） |
| [`07-nonlinear-polynomial-multiplicative-llt/`](07-nonlinear-polynomial-multiplicative-llt/) | **非线性多项式位移 $`\{x+P_i(y)\}`$ 的满尺度槽位精确二分法、全局替换与 $`(k+1)`$ 维联合 Erdős–Kac LLT**：满尺度槽拟多项式界 $`e^{-cm_0^{1/E_s}}`$ 与任意多槽同时全局替换（并证明短差槽 $`n^{\pm i(\log X)^2}`$ 精确反例，故全槽全局替换当且仅当 $`\mathbf{P}\in\mathcal{F}`$）；互异次数族 $`\mathcal{D}`$ 全槽纯指数界 $`e^{-c_*m}`$ 与任意步权 $`w(y)`$ 兼容；$`\mathcal{D}\cup\mathcal{F}`$ 全格点一致 $`(k+1)`$ 维联合 LLT（$`O_{\mathbf{P}}(L^{-1/3})`$）与全部 $`2^{k+1}`$ 种 Liouville 符号模式 | 任意固定零常数项互异整系数多项式族 $`\mathbf{P}`$，支持负位移（条件于全正域 $`V`$）；$`\mathcal{D}`$ 族独立于 `02`，$`\mathcal{F}`$ 族调用伴随稿 `02` 定理 A/C 与推论 2；混合同次族（如 $`0,y^3,y^3+y^2,y^3+2y^2+y`$）显式列为开放情形 | [README](07-nonlinear-polynomial-multiplicative-llt/README.md) · [纸笔手稿](07-nonlinear-polynomial-multiplicative-llt/MANUSCRIPT.md) · [PDF (22 pp)](07-nonlinear-polynomial-multiplicative-llt/paper/main.pdf) · [脚本](07-nonlinear-polynomial-multiplicative-llt/scripts/verify.py)（纸面证明 + 31,600,000 对全枚举核验） |
| [`08-walsh-dirichlet-two-unitary-dichotomy/`](08-walsh-dirichlet-two-unitary-dichotomy/) | **Walsh–Dirichlet 顶层重排 / Top-shell reshaping** $`V_1^*V_1=(D_2/D_1)I`$，$`\operatorname{rank} V_2=D_2`$ | $`k\ge7`$，$`D_1=2^{\lfloor(k-3)/2\rfloor}`$，$`D_2=2^{\lceil(k-3)/2\rceil}`$ | [README](08-walsh-dirichlet-two-unitary-dichotomy/README.md) · [Lean 4.36.0](08-walsh-dirichlet-two-unitary-dichotomy/lean/VerifyAll.lean) |
| [`09-char3-resultant-collapse-and-cartier-vanishing/`](09-char3-resultant-collapse-and-cartier-vanishing/) | **特征 3 结式降维 / Characteristic-three resultant collapse**，对称 V 式与 Cartier 消失反例 | 约化环上按实际次数降维，整环上给出一般位置的判别式符号。固定次数时 $`r<(p-1)M`$ 保证消失 | [README](09-char3-resultant-collapse-and-cartier-vanishing/README.md) · [Lean 4.36.0](09-char3-resultant-collapse-and-cartier-vanishing/lean/VerifyAll.lean) |
| [`10-char3-top-reciprocity-and-kloosterman-collapse/`](10-char3-top-reciprocity-and-kloosterman-collapse/) | **特征 3 顶次互反 / Top-degree reciprocity in characteristic three** | $`r=3M-2`$ 时的符号与加性互反，奇有限域上的 Bessel–Kloosterman 恒等式及有限 Poisson 求和 | [README](10-char3-top-reciprocity-and-kloosterman-collapse/README.md) · [Lean 4.36.0](10-char3-top-reciprocity-and-kloosterman-collapse/lean/VerifyAll.lean) |
| [`11-rci-hardness-implies-goldbach-and-hl/`](11-rci-hardness-implies-goldbach-and-hl/) | **粗糙合数不可区分性 / Rough-composite indistinguishability** | 在筛界与区分优势假设下推出 Goldbach 分拆、无限多固定移位素数对及族极限 $`\rho \to 1`$ | [README](11-rci-hardness-implies-goldbach-and-hl/README.md) · [Lean 4.36.0](11-rci-hardness-implies-goldbach-and-hl/lean/VerifyAll.lean) |

---

## 研究背景与证明方法 / Context and proof method

本合集定位为与 `all-scales-eps-elliott` 并行的通用工具库，覆盖以下十一个方向：
1. **自守形式维度 (`01`)**：超越 Jiang–Lü（*IMRN* 2024）满级无 AP 的 $`L^{-1}`$ 界，借助勘误后的 Harcos 移位卷积与二维上界筛，在任意固定级/特征与移动等差数列上达到匹配下界的最优指数 $`L^{a-2+\eta}`$，并建立非 CM 形式的几乎所有移位联合 Sato–Tate × Erdős–Kac LLT。
2. **高阶非交换傅里叶维度 (`02`)**：将 Teräväinen（`2610.03707v2`，针对素数 $`\Lambda`$）的非交换四角 Type-II 逆定理与自适应素数带 Ramaré 分解结合，把此前纯定性的高阶乘性一致性（MRTTZ / Frantzikinakis–Host）升级为全区间 100% 有效拟多项式界与显式减模定理，同时以 $`n^{2iX^2}`$ 刻画短窗时间截断壁垒。
3. **短区间与移动参数局部化维度 (`03`)**：突破前缀相减的 $`X/L^{1-\varepsilon}`$ 天花板，通过直接局部化重审 Lichtman（`2611.28392v1`）与 Hughes（`2612.15815v1`）的行列式-圆法引擎并引入加权偶数阶 Bonferroni 筛，将有效窗口延拓至任意 $`H\ge X/L^D`$ 与移动 $`\lvert h\rvert,\ell\le L^B`$。
4. **数域与二维短盒调和分析维度 (`04`)**：在任意固定数域 $`\mathcal{O}_K`$ 建立移动理想 AP 双点 Kubilius 全变差耦合与全尺度 EPS 上界；在高斯整数 $`\mathbb{Z}[i]`$ 上证明精确二维 Bessel 剪切律，并攻克覆盖零频与一般加法相位的二维短盒 MRT 估计 $`\mathcal{E}\ll_B L^{-0.91}`$。
5. **高斯整数完整双点 Elliott 与局部极限维度 (`05`)**：将伴随稿 `04` 的二维短盒 MRT 与复平面素元向量行走的图谱转移和极小禁止路径森林编码对接，闭合高斯整数 $`\mathbb{Z}[i]`$ 上普通圆盘双点 Elliott（支持移动位移与非互素类），并推出全尺度完整计数差值 LLT、2D 联合 LLT、$`\tau(z)=\tau(z+1)`$ 及 Liouville/Möbius 四符号密度。
6. **高阶 Rankin–Selberg 平方权与伴随提升维度 (`06`)**：突破素数上 $`\lvert \lambda_\phi(p)\rvert^2`$ 均值为 $`1`$ 的常规相消失效，将 Hughes v1 短变量引擎完整重做至 $`M,N\ge\frac12\exp(L^{0.98})`$ 并结合低高频切换（Thorner 伴随 PNT + Khale 无零区），证明非 CM 新形式平方权对固定移位乘性测试的模型替换，直接给出双新形式固定移位渐近（覆盖 Walsh `2610.40439v2` §1.2.4）与 $`F_\phi`$-加权局部高斯律。
7. **非线性多项式结构与联合 LLT 维度 (`07`)**：刻画非线性多槽构型 $`\{x+P_i(y)\}`$ 中“满尺度槽”与“短差槽”的精确相变（$`n^{\pm i(\log X)^2}`$ 否决一般短差槽全局替换），在互异次数族 $`\mathcal{D}`$ 与全满尺度族 $`\mathcal{F}`$ 上建立任意步权相关界、全局/局部模型替换以及全格点一致 $`(k+1)`$ 维联合 Erdős–Kac LLT。
8. **二进调和分析 (`08`)** 由离散对数线性化和字符正交性证明两种重排的精确秩与等距性质。奇数 $`k`$ 时 V1 为酉矩阵，偶数 $`k`$ 时须除以 $`\sqrt{2}`$ 才是等距映射。
9. **正特征多项式与结式 (`09`)** 通过 Frobenius 映射将 $`T`$ 降至 $`u=T^3`$，区分固定次数与实际次数的 Sylvester 结式，并给出否定一般 Cartier 消失猜想的九项反例。
10. **有限域调和分析 (`10`)** 用多项式余式计算无穷处留数，消去对偶相位中的模逆元，再将有限 Poisson 求和化为局部 Kloosterman 因子的乘积。
11. **粗糙合数与素数对 (`11`)** 用有限集命中数守恒把筛界与不可区分性假设转为素数对存在性。双侧误差控制给出 Hardy–Littlewood 归一化比值的极限，另证明奇偶偏差与不交采样的反演公式。

论文工具 01–07 的文献检索与基线核对截止 **2026-12-13**，各子目录 `README.md` 均逐项列明了具体引用版本、检索范围、已解决范围与剩余开放问题，不作绝对历史首创声明。

---

## 构建与核验 / Build and verification

### 程式化仓库验收门 / Programmatic repository acceptance gate
根目录提供零外部依赖的标准库验收脚本 [`scripts/check_standard.py`](scripts/check_standard.py)，检查轻量工具的双语章节和 Lean 源码禁用词，并校验论文工具的文件完备性、`\author{OurGoldbachProofs}` 署名、`paper/` 临时文件清理、PDF 完整性与页数、`MANUSCRIPT.md` 体量、组织规范双语章节，以及 `README.md` 登记的 SHA-256 与磁盘 `scripts/verify.log` 是否逐字节一致：

```bash
python3 scripts/check_standard.py
```

### 各子目录独立复现 / Per-folder reproduction
在 01–07 的任一子目录 `0X-.../` 内均可单独复现脚本回放或重编 PDF（Python 3.13 + TeX Live `pdflatex` / `latexmk`）：

```bash
python3 -B scripts/verify.py | cmp - scripts/verify.log
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
```

各子目录的验证状态：
- **纸面证明**：全部 7 篇英文论文（共 173 页 PDF）与 7 份中文纸笔推理手稿（共 341.0 KiB）均已完成逐行审稿核对与零报错编译；
- **确定性有限核验**：7 份 `scripts/verify.py` 均已在独立进程双回放通过 `cmp`，SHA-256 见各子目录 `README.md`；
- **Lean 4 形式化**：08–11 已在 `moark` 完成 Lean 4.36.0 编译与公理审计，见 [11 远端复现步骤](11-rci-hardness-implies-goldbach-and-hl/#构建与核验--build-and-verification)、[10 远端复现步骤](10-char3-top-reciprocity-and-kloosterman-collapse/#构建与核验--build-and-verification)、[09 远端复现步骤](09-char3-resultant-collapse-and-cartier-vanishing/#构建与核验--build-and-verification) 和 [08 远端复现步骤](08-walsh-dirichlet-two-unitary-dichotomy/#构建与核验--build-and-verification)。根目录脚本只做静态检查。01–07 的 Lean 规划仍是未编译蓝图。

---

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 仓库初始化与组织规范接入 | `OurGoldbachProofs`（`AGENTS.md`, `LICENSE`, `scripts/check_standard.py`, GitHub About & Topics） | `2026-12-13 00:30 UTC+8`（`2026-12-12 16:30 UTC`，本地初始化与 GitHub 建仓） |
| 首批 4 篇工具论文、纸笔手稿与核验脚本交付 | `OurGoldbachProofs`（`01`–`04` 全量 96 页 PDF、4 份 `MANUSCRIPT.md`、4 份规范 `README.md` 与 `verify.log`） | `2026-12-13 01:03 UTC+8`（`2026-12-12 17:03 UTC`，并行成稿与验收通过） |
| 第二批 3 篇工具论文、纸笔手稿与核验脚本交付 | `OurGoldbachProofs`（`05`–`07` 新增 77 页 PDF、3 份 `MANUSCRIPT.md`、3 份规范 `README.md` 与 `verify.log`，全仓 7/7 通过 `check_standard.py`） | `2026-12-13 02:15 UTC+8`（`2026-12-12 18:15 UTC`，并行成稿、审稿复核与验收通过） |

---

## 论文、引用与许可证 / Paper, citation, and license

- 全部新生成论文均统一署名 **OurGoldbachProofs**（`\author{OurGoldbachProofs}`），遵循 [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)。
- 具体单篇 BibTeX 引用见 01–07 的各子目录 `README.md`。
- 本仓库采用 **Apache-2.0** 许可证，详见 [`LICENSE`](LICENSE)。
