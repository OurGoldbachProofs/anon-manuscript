# 图、超图、拟阵的截断 Hasse 变换、边界奇偶性与拉丁方整除律 / Truncated Hasse Transforms, Boundary Parity, and Latin Divisibility for Graphs, Hypergraphs, and Matroids

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 四库形式化（`GraphMatroid` + `GraphMatroidExt` + `GraphMatroidFrontier` + `GraphMatroidApex`）：79 文件 / 8,514 行 / 422 条定理 / 六大独立内核全部通过 / Four-library Lean 4.36.0 formalization: 79 files, 8,514 lines, 422 theorems, 6/6 independent kernels ACCEPTED**

[GraphMatroid 入口](lean/GraphMatroid.lean) · [GraphMatroidExt 入口](lean/GraphMatroidExt.lean) · [GraphMatroidFrontier 入口](lean/GraphMatroidFrontier.lean) · [GraphMatroidApex 入口](lean/GraphMatroidApex.lean) · [核心日志](scripts/lean_verify.log) · [扩展日志](scripts/ext_verify.log) · [扩展六内核日志](scripts/ext_6kernel.log) · [前沿日志](scripts/graph_matroid_frontier_verify.log) · [前沿六内核日志](scripts/graph_matroid_frontier_6kernel.log) · [顶峰日志](scripts/graph_matroid_apex_verify.log) · [顶峰六内核日志](scripts/graph_matroid_apex_6kernel.log) · [工程配置 / Lakefile](lakefile.toml)

本轻量化 Lean 4.36.0 工具包（`GraphMatroid` + `GraphMatroidCore`，共 **17 文件 / 1,767 行 / 98 条定理**）以零外部公理（严格限于 `[propext, Classical.choice, Quot.sound]`）、**17/17 `leanchecker -v`** 与 **6/6 独立内核验收**（`Lean default`、`Lean paranoid`、`lean4lean`、`nanoda`、`con-leche --verified`、`con-ron --verified`）形式化了四项组合代数与有限域主定理：（1）超越组合零点定理（$`\deg > q - 1`$）的截断 Hasse 变换精确系数判据 `blockCertificate`；（2）任意二元线性边界 $`Lx = b`$ 上环匹配覆盖奇偶性的充要判据 `boundaryCriterion`；（3）对每个合数 $`n \neq 4`$ 成立的 $`\mathbb{Z}/n\mathbb{Z}`$ 规定/禁用斜率映射计数 $`n^2`$ 整除律 `compositeSquare`；以及（4）$`C_{p^a}`$-不变二元区间负载选择的轨道收缩同余 `quotaCount`。

This lightweight Lean 4.36.0 package (`GraphMatroid` + `GraphMatroidCore`, **17 files / 1,767 lines / 98 theorems**) formalizes four combinatorial-algebraic and finite-field main theorems with zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), **17/17 `leanchecker -v` passes**, and **6/6 independent kernel acceptances** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`): (1) the truncated Hasse-transform coefficient test `blockCertificate` beyond Combinatorial Nullstellensatz ($`\deg > q - 1`$); (2) the exact binary linear-boundary ($`Lx = b`$) looped-matching cover parity criterion `boundaryCriterion`; (3) $`n^2`$-divisibility `compositeSquare` of labelled slope-constrained maps on $`\mathbb{Z}/n\mathbb{Z}`$ for every composite $`n \neq 4`$; and (4) the $`C_{p^a}`$-invariant binary interval-load orbit-contraction congruence `quotaCount`.

## 主要结果 / Main results

| 编号 / Thm | 核心定理 / Core Lean 4.36.0 Theorem | 精确陈述与锐利边界 / Statement & Sharpness |
| --- | --- | --- |
| 1 | `blockCertificate` (`Grid`) | 对 $`q = m r`$（$`m > 1`$），截断 Hasse 变换 $`J_m P = \sum_{j<m} (X^q - X)^j D^{[j]} P`$ 在逐变量次数至多 $`q + m - 2`$（$`m = q`$ 时达 $`2q - 2`$）内给出精确非零求值判据，并在 $`q + m - 1`$ 处由 $`X^{m-1}(X^q - X)`$ 达锐利碰撞 / For any factor $`m > 1`$ of $`q = mr`$, $`J_m P = \sum_{j<m}(X^q-X)^j D^{[j]} P`$ gives an exact nonzero-evaluation certificate through per-variable degree $`q + m - 2`$ (up to $`2q - 2`$ when $`m = q`$), sharp at $`q + m - 1`$ |
| 2 | `boundaryCriterion`, `boundaryMultiplicity`, `minimumPatterns` (`BoundaryCover`) | 任意二元线性约束 $`L x = b`$ 上的环匹配覆盖奇偶性与带标签见证和满足 $`\exists x, f(x) \neq 0 \iff \exists S, \sum_w c(U_w \cup S) \neq 0`$；每个极小 $`S`$ 对全部 $`2^{\lvert S\rvert}`$ 模式均有奇数次延拓 / Over $`\mathbb{F}_2`$ with any linear boundary $`Lx = b`$, $`\exists x, f(x) \neq 0 \iff \exists S, \sum_w c(U_w \cup S) \neq 0`$, and every inclusion-minimal $`S`$ has odd extensions for all $`2^{\lvert S\rvert}`$ patterns |
| 3 | `compositeSquare`, `forbiddenCount` (`Composite`) | 对**每个**合数 $`n \neq 4`$ 与任意规定斜率集 $`S`$、禁用斜率集 $`F`$，$`\#\{f : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/n\mathbb{Z} : S \subseteq D(f), F \cap D(f) = \emptyset\}`$ 必被 $`n^2`$ 整除；$`n = 4, S = \{0\}`$ 给 $`24`$（$`16 \nmid 24`$）证锐利 / For every composite $`n \neq 4`$ and any required/excluded slopes $`(S, F)`$ on $`\mathbb{Z}/n\mathbb{Z}`$, the labelled map count is divisible by $`n^2`$ (sharp at $`n = 4`$) |
| 4 | `quotaCount` (`Uniform`, `Orbit`) | 任意带整数区间约束 $`l_v \le \sum B_{ve} x_e \le u_v`$ 的 $`C_{p^a}`$-不变二元选择问题满足 $`N(B) = N(B') + k p^a`$，其中 $`B'`$ 为按唯一 $`p`$ 阶子群轨道收缩后的矩阵 / Any $`C_{p^a}`$-invariant binary interval-load selection satisfies $`N(B) = N(B') + k p^a`$, where $`B'`$ contracts columns along orbits of the unique subgroup of order $`p`$ |

包内同时包含多项 Type-A 反例与小规模拉丁方内核证书（`CharTwoLift`、`ListColoring`、`MatroidParity`、`ParityCovering`、`RainbowLatin`、`SmallLatin`、`HypergraphTensor`、`LatinSign`、`Profiles`、`Torsion`、`Transversal`）。

The package also includes Type-A counterexamples and small Latin-square in-kernel certificates across `CharTwoLift`, `ListColoring`, `MatroidParity`, `ParityCovering`, `RainbowLatin`, `SmallLatin`, `HypergraphTensor`, `LatinSign`, `Profiles`, `Torsion`, and `Transversal`.

## 研究背景与证明方法 / Context and proof method

`blockCertificate` 利用有限域单项式模 $`X^q - X`$ 的 Hasse 导数移位将超过 $`q - 1`$ 次的系数投影至 $`X^m`$ 幂次网格而不发生碰撞；`boundaryCriterion` 经残差列线性无关化将受约束匹配奇偶性归约为极小集合 $`S`$ 的非零和；`compositeSquare` 与 `quotaCount` 则分别利用 $`\mathbb{Z}/n\mathbb{Z}`$ 仿射变换与 $`C_{p^a}`$ 唯一 $`p`$ 阶子群作用产生精确的自由轨道整除因子。

`blockCertificate` uses truncated Hasse-derivative shifts modulo $`X^q - X`$ to separate monomials past per-variable degree $`q - 1`$ on the $`X^m`$-power grid; `boundaryCriterion` reduces constrained matching parity over $`\mathbb{F}_2`$ via residual-column independence to inclusion-minimal witness sets $`S`$; and `compositeSquare` / `quotaCount` exploit affine actions on $`\mathbb{Z}/n\mathbb{Z}`$ and the unique order-$`p`$ subgroup of $`C_{p^a}`$ to extract exact divisibility factors.

## 构建与核验 / Build and verification

依赖固定于 `lean-toolchain`（`leanprover/lean4:v4.36.0`）与 `lake-manifest.json`（Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），全局开启 `autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false` 与 `warningAsError = true`。

```bash
cd 22-graph-hypergraph-matroid-hasse-and-rainbow
lake build --no-ansi
```

完整构建与公理审计记录见 [`scripts/lean_verify.log`](scripts/lean_verify.log)，六大独立内核验证记录（`Lean paranoid`、`lean4lean` 21,494 declarations、`nanoda`、`con-leche --verified` 21,493、`con-ron --verified` 21,493、`Lean default`，全部 **6/6 ACCEPTED**）见 [`scripts/lake_check_paranoid.log`](scripts/lake_check_paranoid.log)。

Full build, per-module `leanchecker -v` (17/17 PASS), and axiom audits are recorded in [`scripts/lean_verify.log`](scripts/lean_verify.log); independent 6-kernel acceptance (`Lean paranoid`, `lean4lean` 21,494 declarations, `nanoda`, `con-leche --verified`, `con-ron --verified`, `Lean default`) is recorded in [`scripts/lake_check_paranoid.log`](scripts/lake_check_paranoid.log).

## 提交与贡献 / Contributions and milestones

- **2026-12-26（初始轻量 Lean 占坑 / Initial lightweight Lean release）**：入库 `GraphMatroid` 与 `GraphMatroidCore`（17 文件 / 1,767 行 / 98 条定理，4,136 个构建任务零警告，17/17 `leanchecker -v` 通过，6/6 独立内核验收通过）。
- **2026-12-26 (Initial lightweight Lean release)**: Published `GraphMatroid` and `GraphMatroidCore` (17 files / 1,767 lines / 98 theorems, 4,136 jobs built with zero warnings, 17/17 `leanchecker -v` PASS, 6/6 independent kernels ACCEPTED).
- **2026-12-26（原地追加 6 内核 `GraphMatroidExt` / In-place addition of 6-kernel `GraphMatroidExt`）**：新增 `GraphMatroidExt` 与 `GraphMatroidExtCore`（25 文件 / 2,503 行 / 137 条定理，4,216 jobs 零警告，25/25 `leanchecker -v` PASS，274/274 标准公理，**6/6 独立内核验收 21,080–21,081 decls**，[扩展日志](scripts/ext_verify.log) · [六内核日志](scripts/ext_6kernel.log)）：全部合数有限群 $`G \not\simeq C_p^2 \implies \lvert G\rvert^2 \mid T(G)`$（`DoubleCosets`）、阿贝尔群整数斜率 $`\lvert G\rvert^2 \mid N(G,S,F)`$、子群格 Möbius 配额压缩、奇偶边界 NP-完全性（`ParityComplexity.satLinear`）、异质 Hasse 截断充要判据、$`n=4`$ 二元 Rota 穷举（51 轨道 = 705,600 对，`RotaFour`）与精确 $`D_8^{\mathrm{red}} = 6{,}210{,}846{,}720`$（`ReducedLatin`）；`#22` 现为 **42 文件 / 4,270 行 / 235 条定理**。
- **2026-12-26（原地追加 6 内核 `GraphMatroidFrontier` / In-place addition of 6-kernel `GraphMatroidFrontier`）**：新增 `GraphMatroidFrontier` 与 `GraphMatroidFrontierCore`（21 文件 / 2,404 行 / 108 条定理，4,104 jobs 零警告，21/21 `leanchecker -v` PASS，108/108 标准公理，**6/6 独立内核验收 14,587–14,588 decls**，[前沿日志](scripts/graph_matroid_frontier_verify.log) · [前沿六内核日志](scripts/graph_matroid_frontier_6kernel.log)）：全部非阿贝尔 $`p^3`$ 阶群完全映射整除 **`p^7 ∣ T(G)`**（`nonabelianCube`，`D_8 = Q_8 = 384` 锐利 `v_2 = 7`）、5D 二元 Rota 行列式张成（2 个遗漏轨道代表元在全部 3,125 词上的 `FiveTensor`/`SecondTensor` 核内验证）、Juenemann 约化同余 `LocalTrace`/`TraceDigits`（`2 D_{2p}^{\mathrm{red}} ≡ -5 p^3 W_p mod p^4`）及奇偶边界复杂性二分 `BooleanForms`；`#22` 现为 **63 文件 / 6,674 行 / 343 条定理**。
- **2026-12-26（原地追加 6 内核 `GraphMatroidApex` / In-place addition of 6-kernel `GraphMatroidApex`）**：新增 `GraphMatroidApex` 与 `GraphMatroidApexCore`（16 文件 / 1,840 行 / 79 条定理，18,282 jobs 零警告，16/16 `leanchecker -v` PASS，79/79 标准公理，**6/6 独立内核验收 `29,164–29,165` decls**，[顶峰日志](scripts/graph_matroid_apex_verify.log) · [顶峰六内核日志](scripts/graph_matroid_apex_6kernel.log)）：零分类假设抽象非阿贝尔 $`p^4`$ 阶群 **`p^9 ∣ T(G)`**（`Quartic.nonabelianQuartic`）、Frobenius 补素数反例 `T(C_{11} ⋊ C_5) ≡ 75 (125)`、`Circulant.fixedCorner`、全奇特征与 $`\mathbb{Z}`$ 系数普适 4D Rota（`OddFour`）、$`\mathbb{F}_8`$ 零坏三元组与 `joint-planar` $`\mathbb{F}_q`$ NP-完全 / 树宽单指数 DP；`#22` 现为 **79 文件 / 8,514 行 / 422 条定理**。
- **2026-12-26（原地追加 6 内核 `GraphMatroidUltimate` / In-place addition of 6-kernel `GraphMatroidUltimate`）**：新增 `GraphMatroidUltimate` 与 `GraphMatroidUltimateCore`（94 文件 / 9,038 行 / 532 条定理，94/94 `leanchecker -v` PASS，532/532 标准公理，**6/6 独立内核验收 `46,848 --verified` decls**，[日志](scripts/ultimate_verify.log) · [六内核日志](scripts/ultimate_6kernel.log)）：全奇素数 $`p \ge 5`$ 非阿贝尔 $`p^3`$ 阶群 **`p^8 ∣ T(G)`**（`OddCube.oddCubeEight`，`v_5(M_{125})=8` 锐利）、奇阿贝尔 $`p`$-群 **`p^{2n+a-1} ∣ T(G)`**（`RankBound`）、全局 **`p^3 ∣ D_{2p+2}^{\mathrm{red}}`** 与 **`p^{k+1} ∣ D_{kp+m}^{\mathrm{red}}`**、特征 2 $`n=4`$ `w(B_s)` 充要判据（`𝔽_4 ⊆ F`）与 $`n=6`$ 锐利极小 `144` 项、外代数树宽 DP 及变 `q` `W[1]`-困难（注：32 阶群仅记录已核验的 `M_{32}` `v_2=34` 与 7 组 `v_2=31`，余下类别留待后续）；`#22` 现为 **173 文件 / 17,552 行 / 954 条定理**。
- **2026-12-26（原地追加 6 内核 `GraphMatroidZenith` / In-place addition of 6-kernel `GraphMatroidZenith`）**：新增 `GraphMatroidZenith` 与 `GraphMatroidZenithCore`（71 文件 / 8,443 行 / 410 条审计定理，71/71 `leanchecker -v` PASS，410/410 标准公理，**6/6 独立内核验收 `41,889 --verified` decls**，[日志](scripts/graph_matroid_zenith_verify.log) · [六内核日志](scripts/graph_matroid_zenith_6kernel.log)）：全局拉丁方 **`p^{3k+⌊k/2⌋} ∣ A_n`** 与 **`p^{k+⌊k/2⌋} ∣ D_n^{\mathrm{red}}`**（`p≥5, 2≤k<p, 1≤m<p`）、**全 `B ∈ GL_4(F)` 四维 Rota 跨度与特征 2 分类**（`𝔽_4 ⊆ F`）、变素数团归约（`8n^2 < q < 16n^2`），以及 **`5^9 ∣ T(UT_3(𝔽_5))`** 与 26 组新 32 阶群日志；`#22` 现为 **244 份 Lean 源码**。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），完整自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
