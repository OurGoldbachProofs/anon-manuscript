# 整数与有理数和积的阿代尔系统 / Adelic Systems for Integer and Rational Sum-Product

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 单库（`IntegerSumProductAdelicSystems`）：18 文件 / 1,695 行 / 183 项标准公理检查 / 6/6 独立内核 ACCEPT / Lean 4.36.0 single-library formalization: 18 files, 1,695 lines, 183 standard-axiom declarations, 6/6 independent kernels ACCEPTED**

[IntegerSumProductAdelicSystems 入口](lean/IntegerSumProductAdelicSystems.lean) · [现代接口](lean/IntegerSumProductAdelicSystems/IspModernInterfaces.lean) · [验证日志](scripts/integer_sum_product_adelic_systems_verify.log) · [工程配置 / Lakefile](lakefile.toml)

> **文献归属与范围 / Literature Attribution and Scope**: 本工具包不对 Orton Thorpe（`Hexagon 2612.03037v1`，无致命逻辑缺口审计）、Alpöge–anon–Claude（`MIT project-03`，`ErdosSzemerediProved`，Lean `4.34.1` 导出经跨版本复放获 `5/6` 内核验收）、`jxzd123452/erdos-52-lean` 或 Bloom–Sawin–Schildkraut–Zhelezov（`arXiv:2605.28781`）声明任何优先权。`IspModernInterfaces.lean` 仅以纯类型参数隔离外部现代定理；`HEIGHT`/`UNIT`/`RATE` 相关渐近推演位于论文/脚本层，无限制高度下的 $`2 - O(1/\log\log n)`$ 亦未在本库形式化。

## 主要结果 / Main results

全部 `18` 份 `.lean` 模块（`1,695` 行，单文件上限 `180` 行，全局 **`0 open`**、`4/4` 严格编译选项）在 Lean `4.36.0`（Mathlib `fc4f59e5`）下以 `warningAsError = true` 编译通过：`18/18` `leanchecker -v` 与 `--fresh` PASS，`183/183` 声明仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（含 `75` 条无条件纯 Mathlib 定理与 `7` 条接口参数化定理），**6/6 独立内核 ACCEPT**（`29,680` / `29,679 --verified`），[日志](scripts/integer_sum_product_adelic_systems_verify.log)。

- **纯 Mathlib 全局算术分离与高度–除数定理（`75` 条无条件定理）**：
  - `global_height_divisor`、`divisor_power_bound`、`dmax_power_bound`、`effective_height_rate`、`subcritical_height`、`select_orthant`、`rational_height_divisor` 与 `common_denominator`/`transfer_fold`/`rational_integer_all_folds`；
  - `p`-进赋值树与素纤维正交：`prime_orthogonality`、`valuation_tree_identity`、`rational_tree_bounds`、`layer_product`、`strip_radical`（收紧至 $`\mathrm{rad}(D)`$）、`solymosi_core`；
  - 全局分离与 Type-A 壁垒：`polynomial_specialization`、`sign_collapse`、`integral_quotient`、`no_integer_root`、`kronecker_obstruction`（阻断 `P^d=2` 整数特化）、`grid_bound`、`joint_contradiction`、`contact_log_le`、`refinement_budget`、`recover_first_digits` 与 `finite_linear_projection`。
- **现代接口参数化定理（`7` 条，隔离于 [`IspModernInterfaces.lean`](lean/IntegerSumProductAdelicSystems/IspModernInterfaces.lean)）**：`marked_lines_grid`、`exceptional_ratios`、`weighted_contact`、`final_average_obstruction`（`TruncatedMarkedLines`）、`abc_support_ceiling`（`EffectiveAbc`）、`unit_union_bound`（`UnitEquationBound`）及 `extension_field_slice`（`ThreeSetsBound`）。

## 研究背景与证明方法 / Context and proof method

在 Bloom–Sawin–Schildkraut–Zhelezov（`arXiv:2605.28781`）证伪 $`\mathbb{R}, \mathbb{C}, \mathbb{Q}_p, \mathbb{F}_q((t))`$ 上的和积猜想后，任何跨越该壁垒的整数/有理数方案都必须利用仅在全局数域成立的多地方算术结构。本工具包在纯 Mathlib 中形式化高度–除数界、$`p`$-进赋值树分解与 Kronecker 特化壁垒，并以零自定义公理的独立接口桥接截断标记线、有效 `abc` 与单位方程。

## 构建与核验 / Build and verification

- 工具链固定为 `leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)），Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 [`lake-manifest.json`](lake-manifest.json)）。
- 标准复现命令：`lake build IntegerSumProductAdelicSystems`（`warningAsError = true`），完整构建、公理检查与 `leanchecker -v` / 6 内核验收输出见 [`scripts/integer_sum_product_adelic_systems_verify.log`](scripts/integer_sum_product_adelic_systems_verify.log)。

## 提交与贡献 / Contributions and milestones

- **2026-12-28（初始交付 6 内核 [`IntegerSumProductAdelicSystems`](lean/IntegerSumProductAdelicSystems.lean) / Initial 6-kernel release）**：新增 `18` 份 `.lean` 模块（`1,695` 行 / `0 open` / `183/183` 标准公理 / `18/18` `leanchecker -v` 与 `--fresh` PASS / **6/6 独立内核 ACCEPT `29,680`/`29,679 --verified`**，[日志](scripts/integer_sum_product_adelic_systems_verify.log)），涵盖 `75` 条无条件纯 Mathlib 全局高度–除数、$`p`$-进树与 Kronecker 壁垒定理以及 `7` 条现代接口参数化定理。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
