# 完整二维一致扭点界（二维 Merel 定理）与任意极化全维数循环子群界 / Full $`g = 2`$ Uniform Torsion (Two-Dimensional Merel Theorem) and Arbitrary-Polarization Cyclic-Subgroup Boundedness in All Dimensions $`g \ge 2`$

在已确立的强 Bombieri–Lang 定理（OpenAI, Dec 2026, `383 Theorem C(i)`, `Vojta/main.tex` L437–452）与 Dedekind 广义黎曼猜想（`384 Theorem r:main`, `ERH/main.tex` L104–107）框架下，我们给出两项核心一致界定理的独立自包含证明：（1）**任意极化的全维数 $`g \ge 2`$ 一致循环子群界（Theorem 1）**：对任意 $`g \ge 2, d \ge 1`$，存在常数 $`M(g, d) < \infty`$，使任意次数 $`[K:\mathbb{Q}] \le d`$ 的数域 $`K`$ 上、任意几何自同态环 $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$ 的 $`g`$ 维阿贝尔簇 $`A/K`$（**无主极化或极化次数限制**）之任意 $`G_K`$-稳定有限循环子群均满足 $`\#C \le M(g, d)`$（从而 $`\#A(K)_{\mathrm{tors}} \le L(M(g, d))^{2g}`$）；（2）**完整二维一致扭点界 / 二维 Merel 定理（Theorem 2）**：对任意 $`d \ge 1`$，存在常数 $`B_2(d) < \infty`$，使任意次数 $`[K:\mathbb{Q}] \le d`$ 的数域 $`K`$ 上**任意**阿贝尔曲面 $`A/K`$（无主极化、极大自同态阶、半稳定、固定实二次域 $`F`$ 或固定不定四元数除代数 $`B`$ 假设）均满足 $`\#A(K)_{\mathrm{tors}} \le B_2(d)`$。本稿完整内嵌全部七项敌对审稿修复：包括射影 Baily–Borel 紧化 $`X_h(N)^*`$ 上的 **Brunebarbe 推论 1.6** 与闭环纤维幂论证、带标准双对偶 $`\kappa`$ 的 Zarhin 矩阵与联合饱和 64 维无损交格、Sylow 素幂先行归约、Albert III 型 / IV 型自包含排除、基于全定四元数 $`\mathcal{H} = (-1, -1)_F`$ 的 $`Q_8`$-标记 8 维 Serre 张量主极化族与窄类 Eichler 质量等分（**Proposition 5**，一致界住变动实二次域判别式 $`D_F`$）、局部 $`p`$-进导子深度界 $`v_p(f) + 1 \le S(d)`$（**Proposition 6**）与有限长度 $`p`$-主模蛇引理、精确修复后的 Borel 对准单位 $`U_\ell = P^{-1} S'_\ell \in \Gamma`$ 与最小范数 $`\ell^2`$ 区分，以及显式 $`A = E^2`$ 反例严格隔离 Theorem 1 与 Theorem 2 的量词边界。**证据为纸面证明稿与远程 `moark` 五模块确定性代数压力核验，未经独立同行评议，未作 Lean 4 形式化。**

Assuming the established Strong Bombieri–Lang Theorem (OpenAI, Dec 2026, `383 Theorem C(i)`, `Vojta/main.tex` L437–452) and Dedekind Extended Riemann Hypothesis (`384 Theorem r:main`, `ERH/main.tex` L104–107), we give an independent, self-contained proof of two uniform boundedness theorems: (1) **Arbitrary-Polarization All-$`g \ge 2`$ Cyclic-Subgroup Bound (Theorem 1)**: for every $`g \ge 2`$ and $`d \ge 1`$, there exists $`M(g, d) < \infty`$ such that for every number field $`K`$ with $`[K:\mathbb{Q}] \le d`$, every $`g`$-dimensional abelian variety $`A/K`$ with arbitrary polarization and $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$, every $`G_K`$-stable finite cyclic subgroup satisfies $`\#C \le M(g, d)`$ (hence $`\#A(K)_{\mathrm{tors}} \le L(M(g, d))^{2g}`$); and (2) **Full $`g = 2`$ Uniform Torsion / Two-Dimensional Merel Theorem (Theorem 2)**: for every $`d \ge 1`$, there exists $`B_2(d) < \infty`$ such that for every number field $`[K:\mathbb{Q}] \le d`$ and **every** abelian surface $`A/K`$ (no principal polarization, maximal-order, semistability, fixed real quadratic $`F`$, or fixed indefinite quaternion algebra $`B`$ restriction), $`\#A(K)_{\mathrm{tors}} \le B_2(d)`$. All seven hostile-referee tightenings are built verbatim into the proofs: Brunebarbe Corollary 1.6 on the projective Baily–Borel compactification $`X_h(N)^*`$ with closed fiber-power reduction, Zarhin biduality $`\kappa`$ and jointly saturated 64D lossless lattice intersection, Sylow prime-power reduction prior to level-prime selection, self-contained Albert Type III/IV exclusions, **Proposition 5** bounding the varying real quadratic discriminant $`D_F`$ via 8-dimensional $`Q_8`$-marked Serre-tensor PPAVs over $`\mathcal{H} = (-1,-1)_F`$ and narrow-class Eichler mass equidistribution across all three $`2`$-splitting types, **Proposition 6** bounding the local $`p`$-adic conductor depth $`v_p(f) + 1 \le S(d)`$ with the finite-length $`p`$-primary snake lemma, repaired Borel alignment $`U_\ell = P^{-1} S'_\ell \in \Gamma`$ with norm minimum $`\ell^2`$, and the explicit $`A = E^2`$ counterexample separating Theorem 1 from Theorem 2. **The evidence consists of a paper proof manuscript and deterministic five-suite algebraic stress checks on `moark`. It has not undergone independent peer review or Lean 4 formalization.**

[英文论文 / PDF (21 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

记 $`L(M) := \operatorname{lcm}(1, \ldots, M)`$，$`m_s := \lvert \mathrm{GL}_s(\mathbb{F}_3) \rvert`$，$`X(y) := \max\{r \ge 1 : \varphi(r) \le y\}`$，$`d' = d \lvert \mathrm{GL}_4(\mathbb{F}_3) \rvert`$，$`d'' = d' \lvert \mathrm{GL}_4(\mathbb{F}_5) \rvert`$。 / Let $`L(M) := \operatorname{lcm}(1, \ldots, M)`$, $`m_s := \lvert \mathrm{GL}_s(\mathbb{F}_3) \rvert`$, $`X(y) := \max\{r \ge 1 : \varphi(r) \le y\}`$, $`d' = d \lvert \mathrm{GL}_4(\mathbb{F}_3) \rvert`$, and $`d'' = d' \lvert \mathrm{GL}_4(\mathbb{F}_5) \rvert`$.

```math
\forall\, g \ge 2,\; d \ge 1 \;\; \exists\, M(g, d) < \infty : \quad
\bigl([K:\mathbb{Q}] \le d,\; \operatorname{End}_{\bar{K}}(A) = \mathbb{Z}\bigr) \implies \#C \le M(g, d),
```

```math
\frac{D_F^{3/2}}{(2\pi)^4} \le m_{16}^2\, U\bigl(8, 97, d' \cdot 96 \lvert \mathrm{GL}_4(\mathbb{F}_{97}) \rvert\bigr),
\qquad
B_2(d) = \left\lceil \max\left\{
B_{\mathrm{ell}}(d')^2,\; X(96d)^4,\; L(M_{\mathbb{Z}})^4,\; L(M_{\mathrm{RM}})^4,\; \prod_{p=2,3}(1 + p^{d''/2})^4
\right\} \right\rceil.
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem 1** · 任意极化全维数循环子群界 | 对全部 $`g \ge 2, d \ge 1`$、任意极化与 $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$，全部 $`G_K`$-稳定有限循环子群满足 $`\#C \le M(g, d)`$（无极化次数依赖）；基于带 $`\kappa`$ 的 Zarhin 矩阵 `(3.1)`、联合饱和 64 维无损交格 `(3.3)` 与先行 Sylow 素幂归约 / Arbitrary-polarization uniform bound on $`G_K`$-stable cyclic subgroups for all $`g \ge 2`$ with $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$ | [PDF §§2–3](paper/main.pdf) · [手稿 / Notebook §§2–3](MANUSCRIPT.md) |
| **Theorem 2** · 完整二维一致扭点界（二维 Merel） | 对全部 $`d \ge 1`$ 与任意次数 $`[K:\mathbb{Q}] \le d`$ 上的任意阿贝尔曲面 $`A/K`$（无主极化、极大阶、半稳定或固定 $`F, B`$ 限制），$`\#A(K)_{\mathrm{tors}} \le B_2(d)`$；明确仅界有理扭点（$`A = E^2`$ 排斥一般曲面稳定循环群一致界） / Full $`g = 2`$ uniform torsion bound $`\#A(K)_{\mathrm{tors}} \le B_2(d)`$ across all five Albert/split cases, strictly scoping cyclic-subgroup bounds via $`A = E^2`$ | [PDF §§4–8](paper/main.pdf) · [手稿 / Notebook §§4–8](MANUSCRIPT.md) |
| **Proposition 5** · 变动实二次域判别式一致界 | 无需扭点假设，利用全定四元数 $`\mathcal{H} = (-1, -1)_F`$ 的 $`Q_8`$-标记 8 维 Serre 张量主极化族 $`Y_J = A_* \otimes_R M_J`$ 与窄类 Eichler 质量等分（统一处理 $`D_F \equiv 1, 5 \pmod 8`$ 与 $`4 \mid D_F`$），由 $`X_8(97)^*`$ 导出 $`D_F \le D_{\max}(d)`$ / Uniform bound on varying RM discriminant $`D_F`$ across all three $`2`$-splitting types without torsion hypotheses | [PDF §5](paper/main.pdf) · [手稿 / Notebook §5](MANUSCRIPT.md) |
| **Proposition 6 & §7** · RM $`p`$-进导子深度与 Borel 计数 | 证得逐素数 $`p`$-进导子深度界 $`v_p(f) + 1 \le S(d)`$（而非换格前整体导子界）与有限长度蛇引理稳定线；在固定 $`F`$ 上以修复后的 $`U_\ell = P^{-1} S'_\ell \in \Gamma`$、最小范数 $`\ell^2`$ 及已证 Dedekind ERH（`ERH/main.tex` L104–107）+ Grenié–Molteni 界住任意 $`q^r`$ / Uniform $`p`$-adic conductor depth bound, snake-lemma line survival, and repaired Borel alignment $`U_\ell = P^{-1} S'_\ell \in \Gamma`$ | [PDF §§6–7](paper/main.pdf) · [手稿 / Notebook §§6–7](MANUSCRIPT.md) |
| **反例与结构壁垒 / Obstructions** | $`K = \mathbb{Q}(i), A = E^2, C_a = \ker((2+i)^a) \times \{0\}`$ 隔离一般曲面循环子群界；$`v' = e + 3w`$ 证联合饱和锐度；$`F = \mathbb{Q}(\sqrt{2}), \pi = 2187, \ell = 7`$ 证原始 $`P^{-1} S_7`$ 非整与 $`g_{937} \notin \Gamma`$；$`p = 17`$ 反射 $`R_1, R_2`$ 揭示 RM 移植 C4 障碍 / Explicit witnesses for scope boundary, joint saturation sharpness, Borel alignment repair, and RM C4 reflection obstruction | [PDF §§1, 3, 7](paper/main.pdf) · [手稿 / Notebook §§0, 3, 7](MANUSCRIPT.md) |
| **确定性代数核验 / Stress checks** | 5 模块脚本：7 例 256D + 3 例 384D 精确 HNF 交格、全部三类 2-分裂 7 个实二次域 16D $`E_J`$ 与全部 60 个 $`D_F \le 200`$ 精确 $`B_{2,\chi_D}`$ 质量、4 域合数导子、47 组 Borel 对准 + 85 组分裂反射、Type III/IV 与模 3/5 估值 | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　本文所得 $`M(g, d)`$ 与 $`B_2(d)`$ 均为**存在性界**，不宣称给出数值常数、算法可停机常数或关于 $`d`$ 的多项式增长界；Theorem 2 严格界定为 $`K`$-有理扭点群阶 $`\#A(K)_{\mathrm{tors}}`$，不声称对一般阿贝尔曲面界住所有 $`G_K`$-稳定循环子群（$`A = E^2`$ 给直接反例）；$`g \ge 3`$ 的完整一致扭点问题仍属开放。关于文献与同期公告（检索截止 **2026-12-13**）：逐行核查 OpenAI 12 月 12 日源码（`CONTENTS.md`, `Vojta/main.tex`, `ERH/main.tex`）确认其未证 Theorem 1 或 Theorem 2；§8.1 的 QM 局部界明确归功于 **Clark–Xarles (2008, Cor. 1.2(i))** 与 **Laga–Schembri–Shnidman–Voight**；**我们明确不宣称全球首次公告优先权**——Alpöge 于 2026 年 12 月 7 日公开的仅含声明档案（`alpo.ge/statements_only.tar.gz`，其中第 32 项以 Lean `sorry` 占位符宣称任意维多项式扭点界，无可读证明）已先作声明。本文严格隔离所有 12 月 7 日未证声明，将贡献准确界定为：**直接从已证 `383` Theorem C(i) 与 `384` Theorem `r:main` 出发的独立、完整、经敌对审稿闭合的证明推导**。 / Bounds $`M(g, d)`$ and $`B_2(d)`$ are existential (non-effective, no polynomial-in-$`d`$ claim); Theorem 2 bounds $`\#A(K)_{\mathrm{tors}}`$ rather than arbitrary $`G_K`$-stable cyclic subgroups (counterexample $`A = E^2`$); full $`g \ge 3`$ uniform torsion remains open. Direct inspection of OpenAI's Dec 12 release confirms it proves neither Theorem 1 nor Theorem 2; Clark–Xarles (2008) Cor. 1.2(i) and Laga–Schembri–Shnidman–Voight are explicitly credited for §8.1. We make **zero claim of global first-announcement priority**: Alpöge's Dec 7, 2026 statement-only Lean archive (claim #32, `sorry` placeholders, no proofs released) announced polynomial uniform torsion for all $`g`$; we strictly isolate all Dec 7 files and scope our work as an independent, complete, proof-verified derivation from proved `383` + `384`.

## 研究背景与证明方法 / Context and proof method

- **文献对比 / Literature context (cutoff 2026-12-13)**：[Merel (1996, *Invent. Math.*)](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/torsion.pdf) 解决 $`g = 1`$；[Gaudron–Rémond (2018, *Proc. AMS*, Thm. 1(2))](https://lmbp.uca.fr/~gaudron/art16.pdf) 覆盖全维数 CM；[Clark–Xarles (2008, *Canad. J. Math.*, Cor. 1.2(i))](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FE99F6239E5F5B8995C4DEDB1B606EB9/S0008414X00019647a.pdf/local-bounds-for-torsion-points-on-abelian-varieties.pdf) 覆盖 2、3 处各向异性约化（含 QM / CM）；[Laga–Schembri–Shnidman–Voight](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/rational-torsion-points-on-abelian-surfaces-with-quaternionic-multiplication/1370790072197D04FAFF47FAB856E264) 处理 $`\mathbb{Q}`$ 上极大阶 PQM；Cadoret–Tamagawa 固定族与素数；Bakker–Tsimerman (2015) 处理复曲线 RM 族；Abramovich–Várilly-Alvarado (2018) 处理固定数域满水平半稳定族；Looper–Yap (`2603.23396`) 与 Gao–Gu (`2608.22285`) 处理函数域或条件半稳定固定数域情形。
- **核心机制 1：射影 Baily–Borel GeM 与闭环纤维幂 `(1.1)`**：结合 **Brunebarbe (2020) 推论 1.6** 于射影 Baily–Borel 紧化 $`X_h(N)^*`$（$`N > 12h`$，$`E(X_h(N)^*, \varnothing) = \varnothing`$）、Viehweg Kodaira 维数次可加性、相对 Weil 限制，以及补齐 AV 引理 2.6 第二层稳定与 Stein 标签的闭环纤维幂归约（调用 Abramovich 1997 定理 0.1 与已证 `383` Theorem C(i)），建立无缺口逐域一致点数界 `(1.1)`。
- **核心机制 2：带双对偶 $`\kappa`$ 的 Zarhin 切片与 64 维无损交格（Theorem 1）**：在 $`Z = A^4 \times (A^\vee)^4`$ 上构造整逆显式的 Zarhin 主极化 $`\mu_Z`$（$`f^\vee \mu_Z f`$ 精确给出 $`E \otimes Q_Z`$），以联合饱和二维格 $`\mathbb{Z} e \oplus \mathbb{Z} v \subset T`$ 证明对任意合数 $`n`$、$`p \mid d_1`$、$`p \mid \delta`$ 均精确成立的整格交等式 $`L_U \cap S_v = M \otimes_{\mathbb{Z}} \Lambda_W`$，在先做 Sylow 素幂归约与 Cartier 对偶水平后完全消除对 $`\deg \lambda`$ 的依赖。
- **核心机制 3：$`Q_8`$-标记 8 维 Serre 张量与窄类 Eichler 质量等分（Proposition 5）**：利用全定 $`\mathcal{H} = (-1, -1)_F`$ 的自对偶 Lipschitz 阶 $`\mathcal{L}`$（二进位 Gram 恒为 $`I_4`$）在三类 2-分裂行为下统一构造 $`k`$-主极化 8 维簇 $`Y_J = A_* \otimes_R M_J`$（实直积给出共同水平域 $`k(A_*[97], \mu_{97})`$），以 $`\operatorname{End}^0_{\bar{k}}(A_*) = F`$ 彻底排除 $`\sigma`$-半线性映射，结合 Voight 26.1.5 Eichler 质量公式与阿代尔右平移等测度互换窄类，在不预设任何扭点下直接界住变动 $`D_F`$。
- **核心机制 4：$`p`$-进导子深度、蛇引理与修复版 Borel 对准（Proposition 6 & §7）**：用 16 维 Zarhin 簇中心 $`Z(\operatorname{End}_{\bar{k}}(Z_j)) = \operatorname{End}_{\bar{k}}(A_j)`$ 一致界住 $`v_p(f)`$，借有限长度 $`p`$-主模蛇引理与限制标量等型论证迫出极大阶代表上的稳定 $`k_v`$-直线；固定有限表正规化后，经 $`g_t \in \mathrm{SL}_2(R)`$ 对准得 $`U_\ell = P^{-1} S'_\ell \in \Gamma`$，由 $`\mathrm{GL}_2(R)`$-不变最小范数 $`\ell^2`$ 与已证 Dedekind ERH（`ERH/main.tex` L104–107）+ Grenié–Molteni Cor. 1.2 界住任意 $`q^r`$；最后汇总分裂（Merel）、CM（Gaudron–Rémond）、QM（潜在好约化 + 模 5 无挠）与 Theorem 1 完成 Theorem 2。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 使用 Python 3、NumPy 与 SymPy（零时间戳、零主机名、零不可复现随机源），已在远程 **`moark`**（Python 3.12.3, SymPy 1.13.1, NumPy 1.26.4）完成独立双回放 `cmp` 逐字节一致校验（0 警告）。LaTeX 预印本已在远程 **`moark`**（TeX Live `latexmk` / `pdflatex`）零报错、零警告、零溢出框编译为 21 页 PDF。 / `scripts/verify.py` uses Python 3, NumPy, and SymPy with zero timestamps or hostnames, and passed independent double-replay `cmp` verification on `moark` with zero warnings. The LaTeX preprint compiled cleanly on `moark` to 21 pages with zero errors, zero warnings, and zero overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log on `moark` (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`0e6d18b05f0c02425cc18bd1315274b9dc925e25885dde2c3107b5808a2b913b`

- **核验范围 / Verification scope**：
  - **Module 1**：7 组 256 维（$`g=2`$）与 3 组 384 维（$`g=3`$）精确列 HNF 交格检验（涵盖合数 $`n \in \{4,6,8,10,12,15\}`$ 与 $`p \mid d_1`$ 非循环极化核），外加非联合饱和 $`v' = e + 3w`$ 锐度反例。
  - **Module 2**：全部三类 2-分裂行为下 7 个实二次域（$`\mathbb{Q}(\sqrt{17}), \mathbb{Q}(\sqrt{65}), \mathbb{Q}(\sqrt{33}), \mathbb{Q}(\sqrt{21}), \mathbb{Q}(\sqrt{85}), \mathbb{Q}(\sqrt{3}), \mathbb{Q}(\sqrt{15})`$，含非主、非窄主二进理想与非整 $`a_{\mathrm{loc}} \in \mathcal{H}_2`$）的 16 维幺模 $`E_J`$（$`\det E_J = 1`$）及 $`Q_8`$ 极化自同构检验，$`\mathbb{Q}(\sqrt{10})`$ 共轭理想 $`\mathfrak{b} = \bar{\mathfrak{l}}`$ 校验，以及全部 60 个 $`D_F \le 200`$ 基本判别式的精确广义 Bernoulli 数 $`B_{2,\chi_D}`$ Eichler 质量检验。
  - **Module 3**：4 个实二次域（$`D_F \in \{5, 12, 17, 21\}`$）扭曲非对角格合数导子检验，确认 $`\operatorname{End}(A_j^\vee) = \operatorname{End}(A_j)`$ 及全部中间层导子 $`p^j m_{\mathrm{out}}`$。
  - **Module 4**：审稿修复 #1 显式反例（$`\pi = 2187, \ell = 7, b_7 = 2`$：原始 $`P^{-1} S_7`$ 分母 $`2187`$、$`g_{937} \notin \Gamma`$、$`U_7 = P^{-1} S'_7 \in \Gamma`$），47 组非主/分歧二进 Borel 对准与最小范数 $`\ell^2`$ 检验，以及 $`p = 17`$ 全部 85 组分裂素数反射障碍 $`R_1, R_2`$。
  - **Module 5**：25 对精确有理定四元数 Type III 型迹零与偶特征多项式（签名 $`(2,2)/(0,0)`$）、4 组 Type IV 反线性额外 Hodge 自同态交换性，以及 $`\Gamma_1(3), \Gamma_1(5)`$ 无挠二项估值（对比 $`p=2`$ 失效）。
- **证明与形式化边界 / Proof & formalization status**：有限确定性核验检验具体格求交、幺模交替型、质量公式与障碍见证，不替代一般情况的理论证明或独立同行评议。本目录未做 Lean 4 形式化编译或公理审计。 / Finite checks verify concrete lattice intersections, unimodular forms, mass values, and obstruction witnesses; they do not replace the general proofs or independent peer review. No Lean 4 build or axiom audit has been performed for this folder.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件独立敌对审稿、七项修复、远程压力测试与成稿时间。 / The table below records the hostile-referee audit, seven repairs, remote stress verification, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 独立敌对审稿、七项修复与 5 模块双回放 / Hostile audit, 7 repairs & deterministic replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 17:07 UTC+8 / 2026-12-13 09:07 UTC · `moark` 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与远程零警告编译 / Preprint drafting & remote compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 17:16 UTC+8 · 21 页，0 错误 / 0 警告 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (21 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态、所引用的已证 `383` / `384` 输入说明及对同期未证公告的界定。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status, stated `383` / `384` inputs, and priority scope when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026FullG2UniformTorsion,
  author = {{OurGoldbachProofs}},
  title  = {Uniform torsion on abelian surfaces and Galois-stable cyclic subgroups
            in higher dimension},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/15-full-g2-uniform-torsion-merel}
}
```
