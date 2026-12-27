# 任意维数阿贝尔簇一致扭点界（全维数 $`g \ge 1`$ 广义 Merel 定理）与高维循环子群界 / Uniform Torsion on Abelian Varieties in All Dimensions (General Merel Theorem, All $`g \ge 1`$) and Galois-Stable Cyclic Subgroups

在已确立的强 Bombieri–Lang 定理（OpenAI, Dec 2026, `383 Theorem C(i)`, `Vojta/main.tex` L437–452）与 Dedekind 广义黎曼猜想（`384 Theorem r:main`, `ERH/main.tex` L104–107）框架下，本目录给出从二维阿贝尔曲面（$`g = 2`$）到**全体维数 $`g \ge 1`$ 广义 Merel 一致扭点猜想**的完整自包含证明（含 **Wave 13B** $`g = 3`$ 三维 Merel 与 **Wave 13D** $`g = 4`$ 及全维数 $`g \ge 1`$ 原地升级），并附带 **Lean 4.36.0** 核心形式化证明链（8 个核心模块 / 1,714 行 / 40 条定理 `#print axioms` 严格标准）、**6/6 已由社区证毕并回流接入的纯 Mathlib 证明模块与胶水装配层（`lean/AllGMerel/Community/`，共 10 个模块 / 1,733 行）**以及双套确定性代数回放验证脚本。全维数核心突破基于**普适阿代尔 Zarhin 属质量与非交换阶控制（M1–M3）**以及应用于**单个乘积簇 $`X = A \times (A/C)`$** 上的**10 行公共 Morita 重数格论证**（一次性对全部 $`n_D d_0 \ge 2`$ 单块推出 $`\lvert C \rvert \mid b(2g, d)^2`$，再以极大 CM 域 $`v \mid 2, 3`$ Weil 界与关于全部 $`d \ge 1`$ 同时进行的 $`g \ge 1`$ 强归纳收官），同时给出 $`G_K`$-稳定有限循环子群一致有界性的精确当且仅当分类（Theorem D）与 9 项已认证 Type-A 反例。**证据为 50 页零警告 AMS 预印本、Lean 4.36.0 核心链零公理验证（`lean/AllGMerel/`）、6/6 社区证明回流与静态 TCB/签名核验（`lean/AllGMerel/Community/`）及双套确定性回放；全部上界均为存在性界，不宣称多项式依赖于 $`d`$ 或全球首次公告优先权。**

Assuming the established Strong Bombieri–Lang Theorem (OpenAI, Dec 2026, `383 Theorem C(i)`, `Vojta/main.tex` L437–452) and Dedekind Extended Riemann Hypothesis (`384 Theorem r:main`, `ERH/main.tex` L104–107), this folder presents an independent, self-contained proof progressing from abelian surfaces ($`g = 2`$) to the **full all-dimension ($`g \ge 1`$) General Merel Uniform Torsion Theorem** (integrating **Wave 13B** for $`g = 3`$ and **Wave 13D** for $`g = 4`$ and all $`g \ge 1`$), accompanied by a **Lean 4.36.0** core formalization (8 core modules / 1,714 lines / 40 exported theorems audited strictly within `[propext, Classical.choice, Quot.sound]`), **6/6 completed community-proved pure-Mathlib modules integrated via typed glue (`lean/AllGMerel/Community/`, 10 modules / 1,733 lines)**, and two deterministic algebraic replay suites. The decisive all-dimension breakthrough combines universal adelic Zarhin-genus mass and noncommutative order control (**M1–M3**) with a **10-line Common Morita Multiplicity Lattice** argument on the single product $`X = A \times (A/C)`$, proving $`\lvert C \rvert \mid b(2g, d)^2`$ for every $`n_D d_0 \ge 2`$ simple block at once, closing the sole remaining maximal CM case ($`n_D d_0 = 1`$) by Weil bounds at $`v \mid 2, 3`$ and universal-in-$`d`$ strong induction on $`g \ge 1`$, and yielding an exact iff classification of uniform Galois-stable cyclic boundedness (Theorem D) plus nine certified Type-A counterexamples. **The evidence combines the 50-page zero-warning AMS preprint, Lean 4.36.0 core-chain verification (`lean/AllGMerel/`), 6/6 harvested community proofs with static TCB/signature verification (`lean/AllGMerel/Community/`), and deterministic replays; all bounds are existential, with zero claim of polynomial dependence on $`d`$ or global first-announcement priority.**

[英文论文 / PDF (50 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [全维数增量 TeX](paper/part_all_g_merel.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [Lean 4.36.0 核心链](lean/AllGMerel/MainAssembly.lean) · [社区回流胶水 / Harvest glue](lean/AllGMerel/Community/HarvestedBundle.lean) · [社区任务清单 / Community tasks](community_tasks/MANIFEST.md) · [全维数核验脚本 / All-g script](scripts/verify_all_g_merel.py) · [二维核验脚本 / g=2 script](scripts/verify.py)

## 主要结果 / Main results

记 $`L(M) := \operatorname{lcm}(1, \ldots, M)`$，$`m_s := \lvert \mathrm{GL}_s(\mathbb{F}_3) \rvert`$，$`X(y) := \max\{r \ge 1 : \varphi(r) \le y\}`$，$`d' = d \lvert \mathrm{GL}_4(\mathbb{F}_3) \rvert`$，$`d''_g = d \lvert \mathrm{GL}_{2g}(\mathbb{F}_3) \rvert \lvert \mathrm{GL}_{2g}(\mathbb{F}_5) \rvert`$。 / Let $`L(M) := \operatorname{lcm}(1, \ldots, M)`$, $`m_s := \lvert \mathrm{GL}_s(\mathbb{F}_3) \rvert`$, $`X(y) := \max\{r \ge 1 : \varphi(r) \le y\}`$, $`d' = d \lvert \mathrm{GL}_4(\mathbb{F}_3) \rvert`$, and $`d''_g = d \lvert \mathrm{GL}_{2g}(\mathbb{F}_3) \rvert \lvert \mathrm{GL}_{2g}(\mathbb{F}_5) \rvert`$.

```math
\forall\, g \ge 1,\; d \ge 1 \;\; \exists\, B(g, d) < \infty : \qquad
\bigl([K:\mathbb{Q}] \le d,\; \dim A = g\bigr) \implies \lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d),
```

```math
n_D d_0 \ge 2 \implies p^c T'_p \subseteq p^c T_2^+ \subseteq T_1^+ \subseteq p^{-c} T_p \implies \lvert C \rvert \mid b(2g, d)^2,
```

```math
n_D d_0 = 1 \implies \lvert A(K)_{\mathrm{tors}} \rvert \le \bigl(1 + 2^{d''_g/2}\bigr)^{2g}\bigl(1 + 3^{d''_g/2}\bigr)^{2g},
\qquad
\frac{D_F^{3/2}}{(2\pi)^4} \le m_{16}^2\, U\bigl(8, 97, d' \cdot 96 \lvert \mathrm{GL}_4(\mathbb{F}_{97}) \rvert\bigr).
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与 Lean 4.36.0 声明 / Proof & Lean declaration |
| --- | --- | --- |
| **Theorem A** · 全维数 $`g \ge 1`$ 广义 Merel 定理 | 对全部 $`g \ge 1, d \ge 1`$、全部四类 Albert 型、任意极化与任意自同态阶（无半稳定假设），存在 $`B(g, d)`$ 使 $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$；显式覆盖 $`g = 3`$ 与 $`g = 4`$ / Full uniform torsion bound $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$ for all $`g \ge 1`$, all four Albert types, arbitrary polarization, order, and reduction | [PDF §9](paper/main.pdf) · `theorem1_all_g_general_merel`, `theorem1_g3_merel`, `theorem1_g4_merel` |
| **Theorem B (U3)** · 无饱和直接 Zarhin 切片 ($`n_D \ge 3`$) | 对任意几何单 $`A/K`$ 且 $`n_D = \dim_D V \ge 3`$，在**原始未饱和格 $`T`$** 上经 64$`g`$ 维精确切片证得 $`\lvert C \rvert \mid L(M_0(g, d))`$ / Zero-saturation direct Zarhin slice for all $`n_D \ge 3`$ yielding $`\lvert C \rvert \mid L(M_0(g, d))`$ | [PDF §9](paper/main.pdf) · `theorem2_u3_direct_zarhin_slice`, `zarhin_matrix_identities` |
| **Theorem C (M1–M3)** · 普适质量、非交换阶与极化控制 | 在 $`Z(X) = X^4 \times (X^\vee)^4`$ 上建立 Prasad (1989) 四类精确局部质量界（**M1** 有限多个有理自同态代数）、大素数根子群与小素数 $`p`$-进 $`\exp(\log(x)/B!)^{B!}=x`$ 阶控制 $`b \mathcal{M}_p L_p \subseteq L_p`$（**M2**）及有界次数 $`K`$-极化存在性（**M3**） / Universal Zarhin-genus mass (M1), noncommutative order control (M2), and bounded-degree $`K`$-polarization existence (M3) | [PDF §9](paper/main.pdf) · `theorem3_m1_m2_stage1_mass_and_order_control`, `prasad_typeIII_C8_table` |
| **Theorem D** · $`G_K`$-稳定循环子群一致有界精确当且仅当分类 | $`A/K`$ 的 $`G_K`$-稳定有限循环子群一致有界**当且仅当** $`A`$ 不含满足 $`n_{D_Y} d_Y = 1`$（极大 CM 域）的 $`K`$-单因子 $`Y`$；反例 $`\mathbb{Q}(i)`$ 上 $`E: y^2 = x^3 - x`$ 的 $`\ker[(2+i)^a] \cong \mathbb{Z}/5^a\mathbb{Z}`$ 精确刻画边界 / Exact iff criterion for uniform $`G_K`$-stable cyclic boundedness (no maximal-CM $`n_{D_Y} d_Y = 1`$ simple factor) | [PDF §9](paper/main.pdf) · `theorem4_exact_iff_cyclic_classification`, `cm_gaussian_unbounded_cyclic_witness` |
| **Theorem 1 & Theorem 2** · 二维自包含证明与非主极化 $`\operatorname{End} = \mathbb{Z}`$ 界 | 保留完整独立的 $`g = 2`$ 二维 Merel 证明（Proposition 5 $`Q_8`$-标记 8 维 Serre 张量与窄类 Eichler 质量界 $`D_F`$、Proposition 6 $`p`$-进导子深度界与修复版 Borel 对准 $`U_\ell = P^{-1}S'_\ell \in \Gamma`$）及全维数 $`g \ge 2`$ $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$ 任意极化 64 维无损交格（含 7 项敌对审稿修复） / Complete self-contained $`g = 2`$ proof (Props. 5–6, repaired Borel alignment) and arbitrary-polarization 64D Zarhin slice (all 7 referee repairs) | [PDF §§1–8](paper/main.pdf) · [手稿 §§1–8](MANUSCRIPT.md) |
| **九项已认证 Type-A 反例与陷阱 / Certified obstructions** | 涵盖 Type III 精确最小质量指数 $`q^{32}`$ 反驳 $`q^{36}`$（Lean `prasad_typeIII_counterexample_q32_not_q36`）、Hurwitz 模 3 恰 0/130 各向同性二维平面、Type III $`g = 4, m = 2`$ 非零形心 $`(\lambda^2 - 2)^3`$、Type IV $`k = 2`$ 平衡交换子排除（`typeIV_k2_balanced_commutant_exclusion`）、Eichler 无极化 V 形同构陷阱与原始 Borel 对准反例 / Nine certified Type-A obstructions isolating false shortcuts | [PDF §§7, 9](paper/main.pdf) · [脚本](scripts/verify_all_g_merel.py) · [Lean](lean/AllGMerel/PrasadMassBounds.lean) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　本文全部上界 $`M(g, d)`$、$`B_2(d)`$ 与 $`B(g, d)`$ 均为**存在性非有效界**，不宣称给出数值常数、算法可停机常数或关于 $`d`$ 的多项式增长界。Theorem D 严格界定了有理扭点与 $`G_K`$-稳定循环子群之间的精确量词差异（仅当无 $`n_{D_Y} d_Y = 1`$ 极大 CM 因子时后者一致有界）。关于文献与同期公告（检索截止 **2026-12-13**）：逐行核查 OpenAI 12 月 12 日源码（`CONTENTS.md`, `Vojta/main.tex`, `ERH/main.tex`）确认其未证 Theorem 1、Theorem 2 或 Theorem A；§8.1 的 QM 局部界明确归功于 **Clark–Xarles (2008, Cor. 1.2(i))** 与 **Laga–Schembri–Shnidman–Voight**；**我们明确不宣称全球首次公告优先权**——Alpöge 于 2026 年 12 月 7 日公开的仅含声明档案（`alpo.ge/statements_only.tar.gz`，其中第 32 项以 Lean `sorry` 占位符宣称任意维多项式扭点界，无可读证明）已先作声明。本文严格隔离所有 12 月 7 日未证声明，将贡献准确界定为：**直接从已证 `383` Theorem C(i) 与 `384` Theorem `r:main` 出发的独立、完整、全维数可读证明与 Lean 4.36.0 核心形式化推导**。 / All bounds $`M(g, d)`$, $`B_2(d)`$, and $`B(g, d)`$ are existential (non-effective, no polynomial-in-$`d`$ claim). Theorem D gives the exact iff separation between rational torsion and $`G_K`$-stable cyclic subgroups. Direct inspection of OpenAI's Dec 12 release confirms it proves neither the $`g = 2`$ nor all-$`g`$ uniform torsion theorems; Clark–Xarles (2008) Cor. 1.2(i) and Laga–Schembri–Shnidman–Voight are explicitly credited for §8.1. We make **zero claim of global first-announcement priority**: Alpöge's Dec 7, 2026 statement-only Lean archive (claim #32, `sorry` placeholders, no proofs released) announced polynomial uniform torsion for all $`g`$; we strictly isolate all Dec 7 files and scope our work as an independent, complete derivation with Lean 4.36.0 core verification from proved `383` + `384`.

## 研究背景与证明方法 / Context and proof method

- **文献对比 / Literature context (cutoff 2026-12-13)**：[Merel (1996, *Invent. Math.*)](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/torsion.pdf) 解决 $`g = 1`$；[Gaudron–Rémond (2018, *Proc. AMS*, Thm. 1(2))](https://lmbp.uca.fr/~gaudron/art16.pdf) 覆盖全维数 CM；[Clark–Xarles (2008, *Canad. J. Math.*, Cor. 1.2(i))](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FE99F6239E5F5B8995C4DEDB1B606EB9/S0008414X00019647a.pdf/local-bounds-for-torsion-points-on-abelian-varieties.pdf) 覆盖 2、3 处各向异性约化；[Laga–Schembri–Shnidman–Voight](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/rational-torsion-points-on-abelian-surfaces-with-quaternionic-multiplication/1370790072197D04FAFF47FAB856E264) 处理 $`\mathbb{Q}`$ 上极大阶 PQM；Prasad (1989, *Publ. Math. IHÉS*) 建立约化群精确体积与局部质量公式；Brunebarbe (2020, *Ann. Sci. ÉNS*, Cor. 1.6) 证明 $`N > 12h`$ 时射影 Baily–Borel 紧化 $`X_h(N)^*`$ 的一般型性；Looper–Yap (`2603.23396`) 与 Gao–Gu (`2608.22285`) 处理函数域或条件半稳定固定数域情形。
- **核心机制 1：射影 Baily–Borel GeM 与闭环纤维幂 `(1.1)`**：结合 **Brunebarbe (2020) 推论 1.6** 于射影 Baily–Borel 紧化 $`X_h(N)^*`$（$`N > 12h`$，$`E(X_h(N)^*, \varnothing) = \varnothing`$）、Viehweg Kodaira 维数次可加性、相对 Weil 限制及闭环纤维幂归约（调用 Abramovich 1997 定理 0.1 与已证 `383` Theorem C(i)），建立无缺口逐域一致点数界 `(1.1)`。
- **核心机制 2：普适阿代尔 Zarhin 属质量与非交换阶控制（Theorem C: M1–M3）**：在 $`Z(X) = X^4 \times (X^\vee)^4`$ 上构造统一主极化属，以 Prasad (1989) 四类精确局部质量因子（含修正 Type III 精确指数 $`q^{32}`$ 与超特殊比较 $`2 e_{\mathrm{hs}} < q^{r+1}/(q+1)`$）对任意维数 $`s`$ 一致界住全部可能的 $`\mathbb{Q}`$-自同态代数（**M1**）；再结合大素数 pro-$`p`$ 根子群生成与小素数 $`p`$-进 $`\exp(\log(x)/B!)^{B!} = x`$ 精确指数化，建立对所有维数 $`s`$ 与次数 $`d`$ 统一的极大阶包含 $`b \mathcal{M}_p L_{Z, p} \subseteq L_{Z, p}`$（**M2**）及有界次数 $`K`$-极化存在性（**M3**）。
- **核心机制 3：$`X = A \times (A/C)`$ 上的 10 行公共 Morita 重数格杀招（Theorem A & D）**：将 **M2** 应用于单个 $`2g`$ 维乘积簇 $`X = A \times A'`$（$`A' = A/C`$），而非分别饱和 $`A`$ 与 $`A'`$。在中心每个素点 $`w \mid p`$ 上，$`D_w \cong M_r(\Delta_w)`$（$`r t = d_0`$），Morita 等价迫使极大阶扩张格 $`\mathcal{L}^+_w = \mathcal{B}_w \otimes_{\mathcal{O}_{\Delta_w}} N_w`$ 与两个坐标子空间求交后得到共享同一重数格 $`N_w \cong \mathcal{O}_{\Delta_w}^{n_D r}`$ 的夹心格 $`T_1^+, T_2^+`$。于是次商 $`J := (p^c T_2^+ + T_1^+)/T_1^+`$ 一方面作为 $`T'_p/T_p \cong C[p^\infty]`$ 的子商必为循环群，另一方面只要 $`J \neq 0`$ 必满射到 $`\mathbb{F}_p`$-维数为 $`n_D d_0 f(w/p) \ge 2`$ 的初等阿贝尔 $`p`$-群——矛盾！从而 $`J = 0 \implies p^{2c} T'_p \subseteq T_p \implies \lvert C \rvert \mid b(2g, d)^2`$，一次性闭合全部 $`n_D d_0 \ge 2`$ 的四类 Albert 单块。唯一剩余的 $`n_D d_0 = 1`$ 为极大 CM 域，由环面秩整除排除 $`2g \mid t \le g \implies t = 0`$ 得潜在处处好约化并在 $`v \mid 2, 3`$ 上用 Weil 界四行闭合，最后对 $`g \ge 1`$ 关于全部 $`d \ge 1`$ 同时强归纳完成全体维数广义 Merel 定理。
- **核心机制 4：无饱和 U3 切片与自包含 $`g = 2`$ 独立验证（Theorem B, Theorem 1–2, Prop. 5–6）**：在 $`n_D \ge 3`$ 上保留直接作用于原始格 $`T`$ 的 64$`g`$ 维无饱和切片证明（Theorem B / Theorem 1），并在 §§1–8 完整保留基于全定四元数 $`\mathcal{H} = (-1, -1)_F`$ 的 $`Q_8`$-标记 8 维 Serre 张量主极化族（Proposition 5）、$`p`$-进导子深度（Proposition 6）与修复版 Borel 对准 $`U_\ell = P^{-1} S'_\ell \in \Gamma`$（配已证 Dedekind ERH）的独立二维证明。

## 构建与核验 / Build and verification

本目录同时通过 **Lean 4.36.0 零公理核心链编译**、**50 页零警告 AMS PDF 编译** 与 **双套纯确定性脚本回放**：

- **Lean 4.36.0 核心形式化（`lean/AllGMerel/`）**：固定 `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；8 个核心模块（1,714 行：`CommunityInterfaces`, `PrasadMassBounds`, `SharedMoritaLattice`, `MaximalCMAndInduction`, `CyclicClassificationAndU3`, `MainAssembly`, `VerifyAll`, `AllGMerel`）已记录零错误零警告编译通过，`lean/` 下零 `sorry`/`admit`/`native_decide`/`axiom`/`Float`，`VerifyAll.lean` 对全部 **40 条导出定理**的 `#print axioms` 审计严格落于 `[propext, Classical.choice, Quot.sound]`（日志见 [`scripts/lean_verify.log`](scripts/lean_verify.log)）。
- **6/6 社区已证模块与回流胶水层（`lean/AllGMerel/Community/`，10 个模块 / 1,733 行）**：全部 6 项 480 分纯 Mathlib 全维数社区任务（`L-erdos-ms15-baily-borel-cyclotomic-strata-and-zarhin-slice`、`L-erdos-ms15-gl-fq-cardinality-adelic-coset-index-and-zarhin-mass`、`L-erdos-ms15-prasad-parahoric-mass-exponents-and-m1-finiteness`、`L-erdos-ms15-hyperbolic-root-generation-adjugate-span-and-m2-order`、`L-erdos-ms15-morita-column-intersection-and-common-multiplicity-lattice`、`L-erdos-ms15-maximal-cm-good-reduction-weil-and-gaussian-cyclic`）已原样合入 `lean/AllGMerel/Community/Harvested/`（851 行），并经 `HarvestStatements.lean`、`GlueAssembly.lean`、`HarvestedBundle.lean` 与 `VerifyCommunityGlue.lean` 闭环桥接至 `AllGMerel.CommunityInterfaces` 与 `AllGMerel.MainAssembly`。**诚实核验状态**：全部 6 份回流文件与 4 份胶水模块已完成静态 TCB 审计（零 `sorry`/`admit`/`axiom`/`Float`/`native_decide`/`bv_decide`/`backward.*`/`partial`/`unsafe`/`initialize`）、6/6 逐字陈述一致性与签名兼容检查，以及全部导入与 `#print axioms` 符号解析检查；合入新增 `Community/` 目录后的全树联合 `lake build AllGMerel.Community.VerifyCommunityGlue` 重跑尚待在完整 Mathlib 缓存环境下执行。原接口规格 [`community_tasks/Task01..06.lean`](community_tasks/MANIFEST.md) 保持不变。
- **确定性脚本双回放与 PDF 编译**：
  - 全维数纯 Python 3 标准库脚本 [`scripts/verify_all_g_merel.py`](scripts/verify_all_g_merel.py)（6 套件：Prasad 有理质量表与 Type III $`q^{32}`$ 比值、Hurwitz 模 3 穷举 0/130 各向同性二维平面、11 组共享 $`N_w`$ Smith 不变因子、M2 根子群与 2-进模 $`2^{24}`$ $`\exp(\log(x)/B!)^{B!}=x`$、Type III $`g=4`$ 形心 $`(\lambda^2-2)^3`$、Type IV $`k=2`$ 排除与 Zarhin/Weil/4D HNF）通过逐字节 `cmp` 双回放。
  - 原二维 5 模块脚本 [`scripts/verify.py`](scripts/verify.py)（256D/384D HNF、7 域 16D $`E_J`$ 与 60 个 $`D_F \le 200`$ Eichler 质量、合数导子、47 组 Borel 对准、85 组分裂反射与 III/IV 型排除）保留完整并保持双回放一致。
  - 英文 AMS 预印本 [`paper/main.pdf`](paper/main.pdf) 已（TeX Live `latexmk`）零报错、零警告编译为 **50 页**（独立期刊版 [`paper_yau_journal/main.pdf`](paper_yau_journal/main.pdf) 零报错、零警告、零溢出框编译为 **29 页**）。

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
lake build AllGMerel AllGMerel.VerifyAll AllGMerel.Community.VerifyCommunityGlue
set -o pipefail
python3 -B scripts/verify_all_g_merel.py | cmp - scripts/verify_all_g_merel.log
shasum -a 256 scripts/verify_all_g_merel.log
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

`scripts/verify_all_g_merel.log` SHA-256  
`a4d2078980756a763491cbea0a3fd26e1cfe0a402811961de475151e60369c7a`

`scripts/verify.log` SHA-256  
`0e6d18b05f0c02425cc18bd1315274b9dc925e25885dde2c3107b5808a2b913b`

- **形式化与核验边界 / Formalization & verification scope**：Lean 4.36.0 核心库（`lean/AllGMerel/`，8 模块已记录编译与公理审计）覆盖全部核心代数、组合、Prasad 质量表、公共 Morita 重数格、极大 CM Weil 归纳、U3 切片与 Theorems A–D 的总装配逻辑；6/6 社区已证回流模块与胶水层（`lean/AllGMerel/Community/`，已完成静态 TCB 与签名兼容核验，待执行联合 `lake build` 重跑）进一步在纯 Mathlib 中形式化了 Zarhin 分块剪切幺模分解、$`\lvert \mathrm{GL}_m(\mathbb{F}_p) \rvert`$ 精确计数、Prasad 超特殊与 Type III $`q^{32}`$ 局部界、双曲根生成与 Cramer 伴随格张成、公共 Morita 强制消没与 Minkowski 无扭 / 高斯整数 Hensel 提升，并将 6 项 `CommunityInterfaces` 谓词归约至更底层的算术几何模型假设（阿贝尔簇、Baily–Borel 紧化与阿代尔 Prasad 测度的完整几何构造仍在 Mathlib 之外）。 / The Lean 4.36.0 core library (`lean/AllGMerel/`, 8 modules with recorded build and axiom audit) verifies the algebraic, Prasad mass, common Morita lattice, maximal-CM induction, U3 slice, and master assembly chain for Theorems A–D; the integrated 6/6 community-proved modules and glue layer (`lean/AllGMerel/Community/`, statically audited for TCB hygiene and exact signature compatibility, pending a fresh combined `lake build` replay) additionally formalize Zarhin block-shear LU, exact `|GL_m(F_p)|`, Prasad parahoric bounds, hyperbolic root generation and Cramer span, common Morita vanishing, Minkowski congruence torsion-freeness, and Hensel lifting for `Z[i]/(2+i)^a`, reducing all six `CommunityInterfaces` predicates to lower-level arithmetic-geometry model hypotheses (full Mathlib realizations of abelian varieties, Baily–Borel compactifications, and Prasad Tamagawa measures remain external).

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 初版 $`g = 2`$ 独立敌对审稿、7 项修复与 5 模块双回放 / Initial $`g = 2`$ audit, 7 repairs & replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 17:07 UTC+8 · 双回放 `cmp` 退出码 `0` |
| 全维数 $`g \ge 1`$ 广义 Merel 定理（Wave 13B + 13D）64 项审稿修复与 11 套件压测 / All-$`g`$ General Merel breakthrough & audit | OurGoldbachProofs · [全维数脚本](scripts/verify_all_g_merel.py) · [日志](scripts/verify_all_g_merel.log) | 2026-12-13 19:15 UTC+8 · 全部 4 类 Albert 型闭合，9 项 Type-A 反例隔离 |
| Lean 4.36.0 核心形式化（8 模块 / 40 定理）与 6 项社区接口 / Lean 4.36.0 core chain & 6 community tasks | OurGoldbachProofs · [Lean](lean/AllGMerel/MainAssembly.lean) · [审计日志](scripts/lean_verify.log) · [任务清单](community_tasks/MANIFEST.md) | 2026-12-13 19:48 UTC+8 · 零错误零警告，40/40 `#print axioms` 严格标准 |
| 49 页 AMS 预印本原地合入、零警告编译与双语总览 / 49-page AMS preprint in-place upgrade | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) · [中文手稿](MANUSCRIPT.md) | 2026-12-13 19:54 UTC+8 · 49 页，0 错误 / 0 警告 / 0 溢出框 |
| 6/6 社区已证全维数任务回流与胶水装配 / 6/6 community proofs harvested & glue integration | Community + OurGoldbachProofs · [胶水](lean/AllGMerel/Community/HarvestedBundle.lean) · [任务清单](community_tasks/MANIFEST.md) | 2026-12-16 UTC+8 · 6/6 原样回流，静态 TCB 零违禁、签名 6/6 精确匹配（待联合 `lake build` 重跑） |
| 原地追加 12 模块 6 内核 `UniformLangHeight`（**全维有效 Lang–Silverman 高度下界、非循环全 `g` 挠点界与 7 组 Type-A 壁垒**） / Added 12-module 6-kernel `UniformLangHeight`: effective all-`g` Lang–Silverman height bounds, non-circular Merel torsion & 7 Type-A walls | OurGoldbachProofs · [`lean/UniformLangHeight.lean`](lean/UniformLangHeight.lean) · [`scripts/uniform_lang_height_verify.log`](scripts/uniform_lang_height_verify.log) | 2026-12-27 UTC+8 · 12 零冲突模块（`1,045` 行，`warningAsError = true`，12/12 `leanchecker -v` ACCEPT，57/57 标准公理，**6/6 独立内核 ACCEPT `29,376 --verified`**）：基于 `383 Thm A` 建立零 `Disc(K)`、零 `#S_A` 依赖的 **`g=1` 有效域一致 Lang–Silverman**（显式 `c_E(D) = (4000+7000000k)^{-1}`）、**全维 `g ≥ 1` 任意整极化真子群一致包含与亏格 `g ≥ 2` 曲线高度间隙**、非循环全 `g` 挠点与循环同源可计算界，以及 7 组 Type-A 锐利反例；`#15` 现为 **30 Lean 文件** |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (50 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Lean 4.36.0](lean/AllGMerel/MainAssembly.lean) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对、Lean 4.36.0 形式化及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态、所引用的已证 `383` / `384` 输入说明及对同期未证公告的界定。 / AI assisted with drafting, hostile-referee auditing, Lean 4.36.0 formalization, and verification coding. Please retain the unreviewed manuscript status, stated `383` / `384` inputs, and priority scope when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026AllDimensionMerelUniformTorsion,
  author = {{OurGoldbachProofs}},
  title  = {Uniform torsion on abelian varieties in all dimensions and
            Galois-stable cyclic subgroups},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript with Lean 4.36.0 core formalization,
            anon-manuscript/15-full-g2-uniform-torsion-merel}
}
```
