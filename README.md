# 中间工具手稿集：无条件解析与乘性数论通用引擎 / Anon Manuscript Collection: Unconditional Analytic and Multiplicative Number Theory Tool Engines

本仓库归档 [OurGoldbachProofs](https://github.com/OurGoldbachProofs) 在解析数论与乘性数论研究中产出的**独立通用中间工具手稿**。每个子目录围绕一个可复用的无条件工具定理展开，统一提供四类产物：遵循 [OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard) 的双语 `README.md`、自包含中文**纸笔推理手稿 `MANUSCRIPT.md`**、以 `OurGoldbachProofs` 署名的英文 AMS LaTeX 论文 `paper/main.tex` 与零报错编译 `paper/main.pdf`，以及零随机性的确定性核验脚本 `scripts/verify.py` 与逐字节回放日志 `scripts/verify.log`。**仓库内所有结论均为无 GRH 的纸面证明稿与有限数值核验，尚未经独立同行评议或 Lean 4 形式化编译。**

This repository archives standalone, reusable **unconditional analytic and multiplicative number theory tool manuscripts** produced by [OurGoldbachProofs](https://github.com/OurGoldbachProofs). Each numbered subfolder is self-contained and adheres to [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard), providing four artifacts: a bilingual `README.md`, a standalone Chinese pen-and-paper derivation notebook (`MANUSCRIPT.md`), a publication-grade English AMS LaTeX preprint (`paper/main.tex` and compiled `paper/main.pdf`, author `OurGoldbachProofs`), and a deterministic verification script (`scripts/verify.py` and byte-for-byte verified `scripts/verify.log`). **All results in this repository are unconditional (GRH-free) paper proof manuscripts with finite deterministic numerical checks; they have not yet undergone independent peer review or Lean 4 formal compilation.**

[![Standard](https://img.shields.io/badge/Standard-math--repository--standard-blue)](https://github.com/OurGoldbachProofs/math-repository-standard)
[![Manuscripts](https://img.shields.io/badge/Tools-4%20complete%20manuscripts%20(96%20pp%20PDF)-brightgreen)](#主要结果--main-results)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

---

## 主要结果 / Main results

| 编号与目录 / Folder | 核心工具定理 / Core Tool Theorem | 范围与主要假设 / Scope & Assumptions | 产物与证据状态 / Artifacts & Status |
| --- | --- | --- | --- |
| [`01-gl2-automorphic-elliott/`](01-gl2-automorphic-elliott/) | **$\mathrm{GL}(2)$ 自守-乘性最优双点 Elliott 与联合 Sato–Tate × Erdős–Kac LLT**：$\lvert S(g)\rvert \ll (X/\ell)L^{a-2+\eta}$（非 CM 省 $1.15117$ 次、CM 省 $1.36338$ 次，带匹配下界 $\gg_\phi XL^{a-2}/y^2$）；几乎所有移位完整 $(\theta_p,\Omega(p+h))$ 联合 LLT（误差 $O_\phi(y^{-3/4})$）与固定移位截断版 | 任意固定级与特征的全纯新形式（权 $\ge 2$，含 CM），$0<\lvert h\rvert\le X$，$1\le\ell\le L^B$（含非互素类），任意 $I\subset[1,X]$，任意 $\lvert g\rvert\le d_C$；定理 A 不依赖 Hughes 预印本，固定移位锐度与 B-比较用 Hughes 定理 7 | [README](01-gl2-automorphic-elliott/README.md) · [纸笔手稿](01-gl2-automorphic-elliott/MANUSCRIPT.md) · [PDF (20 pp)](01-gl2-automorphic-elliott/paper/main.pdf) · [脚本](01-gl2-automorphic-elliott/scripts/verify.py)（纸面证明 + 259,920 对 Hecke 校验） |
| [`02-quasipolynomial-us-multiplicative/`](02-quasipolynomial-us-multiplicative/) | **任意 1-有界乘性函数的拟多项式高阶 $U^s$/Nilsequence 正交与显式减模**：$\|f\|_{U^s[X]}\ll_s \exp(-c_s m_0^{1/E_s})$；显式光滑×粗糙减模 $\|f-f_{\mathrm{pret}}\|_{U^s[X]}\ll_s\exp(-c_s L^{1/E_s})$；7 条推论含 $k$-AP 上 $k$ 维联合 Erdős–Kac LLT（$O_k(L^{-1/3})$）与和积模式；短窗反例 $f_X(n)=n^{2iX^2}$ 否决 $H\le CX^{1-2/s}$ | 固定 $s\ge 2$，任意互素乘性 $\lvert f\rvert\le 1$（可随尺度变），100% 有效常数、无紧致性；依赖 LSS 定理 1.2、Teräväinen `2610.03707v2` 命题 5.2、Leng 定理 4 与 GHS 定理 1.5 | [README](02-quasipolynomial-us-multiplicative/README.md) · [纸笔手稿](02-quasipolynomial-us-multiplicative/MANUSCRIPT.md) · [PDF (23 pp)](02-quasipolynomial-us-multiplicative/paper/main.pdf) · [脚本](02-quasipolynomial-us-multiplicative/scripts/verify.py)（纸面证明 + 确定性重放） |
| [`03-polylog-short-interval-elliott/`](03-polylog-short-interval-elliott/) | **任意多对数短区间与移动参数的直接局部化双点 Elliott**：对所有 $H\ge X/L^D$、$1\le\lvert h\rvert,\ell\le L^B$，单/双侧 M 型给出 $\lvert C_I\rvert\ll L^{-r/2+\varepsilon}$ 与精细幅度界 $L^{o(1)}e^{-W_1-W_2}$；严格证伪一般 $f_1$ 的统一整次界并给出短窗混合下界 $\gg_D U/L$ | 任意固定 $B,D>0$，$I\subset[X,2X]$，允许非互素类；依赖 Lichtman `2611.28392v1` / Hughes `2612.15815v1` 引理框架，常数因 Siegel–Walfisz 无效；附面向 `all-scales-eps-elliott` 的未编译 Lean 4.36 蓝图 | [README](03-polylog-short-interval-elliott/README.md) · [纸笔手稿](03-polylog-short-interval-elliott/MANUSCRIPT.md) · [PDF (29 pp)](03-polylog-short-interval-elliott/paper/main.pdf) · [脚本](03-polylog-short-interval-elliott/scripts/verify.py)（纸面证明 + 7 组确定性检查） |
| [`04-numberfield-kubilius-and-2d-mrt/`](04-numberfield-kubilius-and-2d-mrt/) | **全数域移动 AP 双点 Kubilius 耦合、全尺度 EPS 上界与高斯二维短盒 MRT**：$\mathcal{O}_K$ 双点赋值全变差 $O_{K,\mathcal{B}}(\ell^{-10})$；全数域完整 EPS 上界 $O(U^{-1/2}), O(U^{-1})$；高斯二维短盒估计 $\mathcal{E}\ll_B L^{-0.91}$（覆盖零频与一般加法相位，对 $\lambda_{\mathbb{Z}[i]},\mu_{\mathbb{Z}[i]}$ 任意 $D\to\infty$ 给 $o(1)$）；二维 Bessel 剪切律 | 固定数域 $K$ 与 Minkowski Lipschitz 域 $\mathcal{B}$，$N\mathfrak{a}\le X^{1/4}$；二维短盒在明确非拟态距离条件及 $\exp(L^{0.99})\le D\le X$ 下成立；一般固定移位高斯双点 Elliott 仍缺二维图算子估计 | [README](04-numberfield-kubilius-and-2d-mrt/README.md) · [纸笔手稿](04-numberfield-kubilius-and-2d-mrt/MANUSCRIPT.md) · [PDF (24 pp)](04-numberfield-kubilius-and-2d-mrt/paper/main.pdf) · [脚本](04-numberfield-kubilius-and-2d-mrt/scripts/verify.py)（纸面证明 + 确定性重放） |

---

## 研究背景与证明方法 / Context and proof method

本合集定位为与 `all-scales-eps-elliott` 并行的通用工具库，分别沿四个正交维度推进 2025–2026 年解析与乘性数论前沿：
1. **自守形式维度 (`01`)**：超越 Jiang–Lü（*IMRN* 2024）满级无 AP 的 $L^{-1}$ 界，借助勘误后的 Harcos 移位卷积与二维上界筛，在任意固定级/特征与移动等差数列上达到匹配下界的最优指数 $L^{a-2+\eta}$，并建立非 CM 形式的几乎所有移位联合 Sato–Tate × Erdős–Kac LLT。
2. **高阶非交换傅里叶维度 (`02`)**：将 Teräväinen（`2610.03707v2`，针对素数 $\Lambda$）的非交换四角 Type-II 逆定理与自适应素数带 Ramaré 分解结合，把此前纯定性的高阶乘性一致性（MRTTZ / Frantzikinakis–Host）升级为全区间 100% 有效拟多项式界与显式减模定理，同时以 $n^{2iX^2}$ 刻画短窗时间截断壁垒。
3. **短区间与移动参数局部化维度 (`03`)**：突破前缀相减的 $X/L^{1-\varepsilon}$ 天花板，通过直接局部化重审 Lichtman（`2611.28392v1`）与 Hughes（`2612.15815v1`）的行列式-圆法引擎并引入加权偶数阶 Bonferroni 筛，将有效窗口延拓至任意 $H\ge X/L^D$ 与移动 $|h|,\ell\le L^B$。
4. **数域与二维短盒调和分析维度 (`04`)**：在任意固定数域 $\mathcal{O}_K$ 建立移动理想 AP 双点 Kubilius 全变差耦合与全尺度 EPS 上界；在高斯整数 $\mathbb{Z}[i]$ 上证明精确二维 Bessel 剪切律，并攻克覆盖零频与一般加法相位的二维短盒 MRT 估计 $\mathcal{E}\ll_B L^{-0.91}$。

全部文献检索与基线核对截止 **2026-12-13**，各子目录 `README.md` 均逐项列明了具体引用版本、检索范围、已解决范围与剩余开放问题，不作绝对历史首创声明。

---

## 构建与核验 / Build and verification

### 程式化仓库验收门 / Programmatic repository acceptance gate
根目录提供零外部依赖的标准库验收脚本 [`scripts/check_standard.py`](scripts/check_standard.py)，可在 0.2 秒内校验全部子目录的文件完备性、`\author{OurGoldbachProofs}` 署名、`paper/` 临时文件清理、PDF 完整性与页数、`MANUSCRIPT.md` 体量、组织规范双语章节，以及 `README.md` 登记的 SHA-256 与磁盘 `scripts/verify.log` 是否逐字节一致：

```bash
python3 scripts/check_standard.py
```

### 各子目录独立复现 / Per-folder reproduction
在任意子目录 `0X-.../` 内均可单独复现脚本回放或重编 PDF（Python 3.13 + TeX Live `pdflatex` / `latexmk`）：

```bash
python3 -B scripts/verify.py | cmp - scripts/verify.log
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
```

各子目录的验证状态：
- **纸面证明**：全部 4 篇英文论文（共 96 页 PDF）与 4 份中文纸笔推理手稿均已完成逐行审稿核对与零报错编译；
- **确定性有限核验**：4 份 `scripts/verify.py` 均已在独立进程双回放通过 `cmp`，SHA-256 见各子目录 `README.md`；
- **Lean 4 形式化**：本仓库**不含**已编译的 Lean 4 证明，各子目录中出现的 Lean 4.36 规划均显式标注为未编译蓝图。

---

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 仓库初始化与组织规范接入 | `OurGoldbachProofs`（`AGENTS.md`, `LICENSE`, `scripts/check_standard.py`, GitHub About & Topics） | `2026-12-13 00:30 UTC+8`（`2026-12-12 16:30 UTC`，本地初始化与 GitHub 建仓） |
| 首批 4 篇工具论文、纸笔手稿与核验脚本交付 | `OurGoldbachProofs`（`01`–`04` 全量 96 页 PDF、4 份 `MANUSCRIPT.md`、4 份规范 `README.md` 与 `verify.log`） | `2026-12-13 01:03 UTC+8`（`2026-12-12 17:03 UTC`，并行成稿与验收通过） |

---

## 论文、引用与许可证 / Paper, citation, and license

- 全部新生成论文均统一署名 **OurGoldbachProofs**（`\author{OurGoldbachProofs}`），遵循 [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)。
- 具体单篇 BibTeX 引用见各子目录 `README.md`。
- 本仓库采用 **Apache-2.0** 许可证，详见 [`LICENSE`](LICENSE)。
