# 凝聚与固态上同调及液态算子理想常数 / Light Condensed & Solid Cohomology and Liquid Banach Operator-Ideal Constants

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · 完全自包含 Lean 4.36.0 形式化（`CondensedDeep` 68 文件 / 7,038 行 / 547 个命名声明 + `CondensedAnalytic` 155 份依赖闭包）：68/68 `leanchecker -v`，4/4 旗舰出口 6/6 独立内核验收 / Self-contained Lean 4.36.0 formalization (`CondensedDeep` 68 files / 7,038 lines / 547 named declarations + 155-file `CondensedAnalytic` dependency closure): 68/68 `leanchecker -v`, 4/4 flagships accepted by 6/6 independent kernels**

[Lean 4.36.0 入口 / Lean entry](lean/CondensedDeep.lean) · [核心模块 / Core modules](lean/CondensedDeep/) · [自包含依赖闭包 / Dependency closure](lean/CondensedAnalytic/) · [构建与公理日志 / Build log](scripts/lean_verify.log) · [六内核审计 / 6-kernel log](scripts/lake_check_paranoid.log) · [工程配置 / Lakefile](lakefile.toml)

本轻量化 Lean 4.36.0 工具包以**完全自包含**方式（零外部非 Mathlib 缓存依赖，包含全部 155 份 `CondensedAnalytic` 与 11 份 `DerivedCondensed` 传递依赖闭包，共 234 份源码，18,718 个构建任务零警告零错误通过，见 [`scripts/self_contained_build.log`](scripts/self_contained_build.log)）形式化了轻凝聚 / 固态射影与阿代尔上同调以及液态 Banach 算子理想常数 `C1` 与 `C3` 的双侧严格突破。`CondensedDeep`（68 文件 / 7,038 行 / 547 个命名声明）全部 547 项声明仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，**68/68 `leanchecker -v` 通过**，且四大旗舰出口（`Cohomology`、`DiscreteExt`、`Composition`、`Identity`）全部通过 **6/6 独立内核验收**（`Lean default`、`Lean paranoid`、`lean4lean`、`nanoda`、`con-leche --verified`、`con-ron --verified`）。

This lightweight, **fully self-contained** Lean 4.36.0 package (zero external non-Mathlib cache dependencies; bundles the complete 155-file `CondensedAnalytic` and 11-file `DerivedCondensed` transitive dependency closure, 234 files total, 18,718 jobs built with zero errors/warnings in [`scripts/self_contained_build.log`](scripts/self_contained_build.log)) formalizes light-condensed/solid profinite and adelic cohomology together with strict improvements on the liquid Banach operator-ideal constants `C1` and `C3`. All 547 named declarations of `CondensedDeep` (68 files / 7,038 lines) depend solely on `[propext, Classical.choice, Quot.sound]`, pass **68/68 `leanchecker -v`**, and all four flagship exports (`Cohomology`, `DiscreteExt`, `Composition`, `Identity`) are accepted by **6/6 independent kernels** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`).

## 主要结果 / Main results

| 领域 / Area | 核心 Lean 4.36.0 结果 / Core Verified Results | 内核验证 / Kernel Audit |
| --- | --- | --- |
| 轻射影固态上同调（B4） / Light profinite solid cohomology | `disc_solid`, `ext_prodZ_discrete_zero`, `hom_prodZ_discrete_equiv`（$`\mathrm{Hom}(\prod_{\mathbb{N}}\mathbb{Z}, dA) \simeq_+ A^{(\mathbb{N})}`$ 且对所有离散 $`A`$ 有 $`\mathrm{Ext}^{m\ge 1}=0`$）、任意轻射影测度因子 `measure_factor`、`dirac_ext_bijective`、`hom_measure_discrete`（$`C(T, A)`$） | `Cohomology` **6/6 kernels** (44,337 decls) |
| 混合进制进位分解与局部/阿代尔 `Ext` / Adelic & local `Ext` | `completionSections`, `diagonal_sequence`, `presented_ext_high`, `ext_adic_discrete`, `ext_profinite_discrete`, `ext_adelic_quotient_discrete`：$`\mathrm{Ext}^1(\mathbb{Z}_p,\mathbb{Z}) \simeq \mathbb{Q}_p/\mathbb{Z}_p`$、$`\mathrm{Ext}^1(\widehat{\mathbb{Z}},\mathbb{Z}) \simeq \mathbb{Q}/\mathbb{Z}`$、$`\mathrm{Ext}^1(\widehat{\mathbb{Z}}/\mathbb{Z},\mathbb{Z}) \simeq \mathbb{Q}`$、$`\mathrm{Ext}^1(\mathbb{A}_f/\mathbb{Q},\mathbb{Z}) \simeq \mathbb{Q}`$ 及 `adic_self_ext`/`adic_end`/`adic_cross`/`cross_prime` | `DiscreteExt` **6/6 kernels** (43,414 decls) |
| 算子理想常数 `C1` 双侧严格收紧 / Strict `C1` bracket | $`1.03071981531118598 < K \le \frac{27}{16}(1 - 4\cdot 10^{-6})^3 = \frac{421869937520249973}{250000000000000000} < 1.68748`$ | `Composition` **6/6 kernels** (31,893 decls) |
| 算子理想常数 `C3` 砸破 $`29/18`$ / `C3` strictly below $`29/18`$ | $`3/2 \le \beta \le \rho < 1.610045631011 < 1148/713 < 29/18`$，其中 $`\rho`$ 为 $`10\rho^3 - 30\rho^2 + 23\rho - 1 = 0`$ 在 $`[8/5, 29/18]`$ 内的唯一根 | `Identity` **6/6 kernels** (48,614 decls) |

## 研究背景与证明方法 / Context and proof method

`CondensedDeep` 通过显式混合进制进位射影分解与对角截面引理绕开复杂的连续上同调极限，在轻凝聚范畴中直接算出 $`\mathbb{Z}_p`$、$`\widehat{\mathbb{Z}}`$、$`\widehat{\mathbb{Z}}/\mathbb{Z}`$ 与 $`\mathbb{A}_f/\mathbb{Q}`$ 对所有离散群的 `Hom` 与 `Ext`；并在算子理想侧通过精确有理覆盖证书与三次多项式根区间包络同时收紧 `C1` 与 `C3`。

`CondensedDeep` computes `Hom` and `Ext` of $`\mathbb{Z}_p`$, $`\widehat{\mathbb{Z}}`$, $`\widehat{\mathbb{Z}}/\mathbb{Z}`$, and $`\mathbb{A}_f/\mathbb{Q}`$ against all discrete abelian groups via explicit mixed-radix carry resolutions and diagonal section lemmas, and sharpens both `C1` and `C3` using exact rational covering certificates and cubic-root interval enclosures.

## 构建与核验 / Build and verification

依赖固定于 `lean-toolchain`（`leanprover/lean4:v4.36.0`）与 `lake-manifest.json`（Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），全局开启 `autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false` 与 `warningAsError = true`。

```bash
cd 23-condensed-solid-cohomology-and-liquid-operator-ideals
lake build CondensedDeep --no-ansi
```

完整构建与公理审计记录见 [`scripts/lean_verify.log`](scripts/lean_verify.log)，四项旗舰出口的六内核验收记录见 [`scripts/lake_check_paranoid.log`](scripts/lake_check_paranoid.log)。

Full build, `leanchecker -v` (68/68 PASS), and axiom audits are recorded in [`scripts/lean_verify.log`](scripts/lean_verify.log); 6-kernel acceptance across all 4 flagships is recorded in [`scripts/lake_check_paranoid.log`](scripts/lake_check_paranoid.log).

## 提交与贡献 / Contributions and milestones

- **2026-12-26（初始轻量 Lean 占坑 / Initial lightweight Lean release）**：入库完全自包含的 `CondensedDeep`（68 文件 / 7,038 行 / 547 项声明）与 `CondensedAnalytic`（155 份传递依赖文件），68/68 `leanchecker -v` 与 4/4 旗舰 **6/6 独立内核验收通过**。
- **2026-12-26 (Initial lightweight Lean release)**: Published fully self-contained `CondensedDeep` (68 files / 7,038 lines / 547 declarations) bundled with its 155-file `CondensedAnalytic` transitive dependency closure (68/68 `leanchecker -v`, 4/4 flagships **6/6 independent kernels ACCEPTED**).
- **2026-12-26（原地追加 6 内核 `CondensedDeepExt` / In-place addition of 6-kernel `CondensedDeepExt`）**：入库 [`CondensedDeepExt`](lean/CondensedDeepExt.lean)（88 文件 / 8,015 行 / 509 条手写定理 / 805 项命名声明，4,652 jobs 零警告，88/88 `leanchecker -v` PASS，805/805 标准公理，**13/13 旗舰组 = 78/78 独立内核验收**，[构建日志](scripts/deep_ext_verify.log) · [6 内核日志](scripts/deep_ext_6kernel.log)）：补齐全部 25 格全局 `RHom`（$`\mathbb{Z}, \widehat{\mathbb{Z}}, \mathbb{Q}, \mathbb{A}_f, \mathbb{A}_f/\mathbb{Q}`$）与 3 格局部 $`\mathbb{Q}_p`$、环同构 $`\mathbb{Q} \simeq \mathrm{End}(\widehat{\mathbb{Z}}/\mathbb{Z}) \simeq \mathrm{End}(\mathbb{A}_f/\mathbb{Q})`$、全部 9 项导来固态张量律、`R^1\lim \ne 0` 不可数满射反例、**`C1` 严格收紧至 $`< 1.6874671`$**（`Price.ratio_upper`）、6 类线性权候选排除（$`< 1.028`$）与 **`C3` 对偶壁垒**（`C3Mean.no_certificate`）。说明：默认构建 `lake build CondensedDeep` 保持 100% 自包含；`CondensedDeepExt` 额外依赖 11 行作用域适配接口 `SolidDerivedAPI`（指向预编译固态导来张量基库），故暂列为伴随已验证源码而非 `defaultTargets`。
- **2026-12-26（原地追加 6 内核 `CondensedFrontier` / In-place addition of 6-kernel `CondensedFrontier`）**：入库伴随已验证源码 [`CondensedFrontier`](lean/CondensedFrontier.lean)（88 模块 / 7,772 行 / 683 项命名声明，1,552 jobs 零警告，88/88 `leanchecker -v` PASS，683/683 标准公理，**19/19 旗舰组 = 114/114 独立内核验收**，[构建日志](scripts/condensed_frontier_verify.log) · [6 内核日志](scripts/condensed_frontier_6kernel.log)）：**`C1` 双侧击穿**（上界 **`K ≤ 5399433/3200000 = 1.6873228125`**、下界 **`1.03313125`**）、**`C3` 相关压缩逃逸**（`p_* → p_† = 2/(4-√3) ≈ 0.881854`）、`Rectangular.no_saving` 与非阿基米德固态导来代数（`[C_p, H_p] ≃ B_p`、`[B_p, H_p] ≃ C_p`、`C_p ⊗^L_■ C_p ≃ c_0(ℕ^2, H_p)`、`C_p ⊗^L_■ H_q = 0`）；`#23` 现为 **410 份 Lean 源码**。
- **2026-12-26（原地追加 6 内核 `CondensedApex` / In-place addition of 6-kernel `CondensedApex`）**：入库伴随已验证源码 [`CondensedApex`](lean/CondensedApex.lean)（105 模块 / 10,292 行 / 808 项命名声明，1,894 jobs 零警告，105/105 `leanchecker -v` PASS，808/808 标准公理，**21/21 旗舰组 = 126/126 独立内核验收**，[构建日志](scripts/condensed_apex_verify.log) · [6 内核日志](scripts/condensed_apex_6kernel.log)）：**`C1` 上界击破 `1.687`**（Lean **`26991981/16000000 = 1.6869988125`**）、下界 20 位见证 **`> 1.03313168548090334320`** + 25 排除、**`C3` 真指数击破 `ρ`**（Lean **`133/83 = 1.6024096... < ρ`**）、伪分解 `p = 0.89818`、非阿基米德固态导来对偶（`[Q_p, H_p/C_p/B_p]`）、全部 9 同素混合张量与 Weierstrass 除法 `B_p/(f) ≃ H_p^d`；`#23` 现为 **515 份 Lean 源码**。
- **2026-12-26（原地追加 6 内核 `CondensedZenith` / In-place addition of 6-kernel `CondensedZenith`）**：入库伴随已验证源码 [`CondensedZenith`](lean/CondensedZenith.lean)（89 模块 / 7,650 行 / 729 项命名声明，`warningAsError = true`，89/89 `leanchecker -v` PASS，729/729 标准公理，**35/35 导出组 = 210/210 独立内核验收**，[构建日志](scripts/condensed_zenith_verify.log) · [6 内核日志](scripts/condensed_zenith_6kernel.log)）：**`C3` 真指数击破至 `β ≤ 11/7 < 1.58`**、`C3` 伪联合投影 `p ≤ 0.92562`、**`C1` 上界击破至 `674703/400000 = 1.6867575 < 1.6868`**（论文 `13491981/8000000 < 1.6865`）、下界 **`> 1.034031717`**、双变量可分 Koszul、**`[Q_p, Q_p] ≃ (ker ρ)[0]` 与 `Ext^{>0}(Q_p,Q_p)=0` 及 `End(Q_p) ≅ M/J`**；`#23` 现为 **604 份 Lean 源码**。
- **2026-12-26（原地追加 6 内核旗舰 `CondensedCrown` / In-place addition of 6-kernel flagship `CondensedCrown`）**：新增 [`CondensedCrown`](lean/CondensedCrown.lean)（117 新模块 / 9,352 行 / 740 项命名声明，`warningAsError = true`，117/117 `leanchecker -v` PASS，740/740 标准公理，**17 导出组 = 102/102 独立内核验收**，[构建日志](scripts/condensed_crown_verify.log) · [内核检查日志](scripts/condensed_crown_lake.log)）：**`C3` 真指数无条件击破 `11/7` 至 `β ≤ 28874/18375`**（论文递归 **`< 1.56431711309804`**）、**`C1` 上界无条件击破 `1.6865` 至 `53967897/32000000 = 1.68649678125`**、**非可分双变量 Weierstrass Koszul 精确性**与 **`p`-adic Calkin 代数 `End(Q_p)` 完全分类**（所有非零代数双边理想为 `p^k A`，中心 `ℤ_[p]`，`End(Q_p ⊗ ℚ_p)` 为单环）；`#23` 现为 **721 份 Lean 源码**。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
