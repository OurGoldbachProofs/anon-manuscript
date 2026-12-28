# Kneser–Poulsen 升维、体积比较与单墙反例 / Kneser–Poulsen Higher-Lift Volume Comparisons and Single-Wall Counterexamples

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · Lean 4.36.0 形式化（`KneserPoulsenHigherLiftSystems`：47 文件 / 4,991 行 / 641 条声明 / 6/6 内核 ACCEPT）/ Lean 4.36.0 formalization (`KneserPoulsenHigherLiftSystems`: 47 files, 4,991 lines, 641 declarations, 6/6 kernels ACCEPT)**

[入口 / Root](lean/KneserPoulsenHigherLiftSystems.lean) · [构建日志 / Build Log](scripts/kneser_poulsen_higher_lift_systems_build.log) · [导出日志 / Export Log](scripts/kneser_poulsen_higher_lift_systems_export.log) · [六内核日志 / 6-Kernel Log](scripts/kneser_poulsen_higher_lift_systems_kernels.log) · [工程配置 / Lakefile](lakefile.toml)

本目录收拢针对 **Kneser–Poulsen 猜想（1955）** 在 $`N \ge d + 6`$（Arman–Bondarenko–Prymak–Radchenko `arXiv:2611.41086` 之后）的纯 Mathlib 升维体积比较与单墙反例形式化（`47` 个 `.lean` 模块 / `4,991` 行 / 最长 `174` 行 / `0 open` / `641/641` 公理严格限于标准公理 `[propext, Classical.choice, Quot.sound]` / `6/6` 独立内核 ACCEPT `63,504`/`63,503 --verified`）。

This folder collects a pure-Mathlib Lean 4.36.0 formalization of higher-lift volume comparisons and single-wall counterexamples for the **Kneser–Poulsen Conjecture (1955)** beyond $`N \le d + 5`$ (Arman–Bondarenko–Prymak–Radchenko `arXiv:2611.41086`): `47` modules, `4,991` lines (max `174` lines), `0 open`, `641/641` declarations strictly within `[propext, Classical.choice, Quot.sound]`, and `6/6` independent kernels ACCEPT (`63,504`/`63,503 --verified`).

## 主要结果 / Main results

| 层次 / Tier | 核心定理 / Core Lean 4.36.0 Theorems | 模块 / Module |
| --- | --- | --- |
| 纯 Mathlib（无条件） | 任意有限球数、任意非负半径：若联合秩 $`J \le d+2`$ 或 Gram 差秩 $`r \le 5`$，并集与交集体积不等式同时成立（涵盖平面任意球数与 $`N \le d+3`$） | [`KphDirect`](lean/KneserPoulsenHigherLiftSystems/KphDirect.lean), [`KphClassical`](lean/KneserPoulsenHigherLiftSystems/KphClassical.lean) |
| 纯 Mathlib（无条件） | $`d+2`$ 维有限段中间构形软桥接（一维或二维距离夹层即足够） | [`KphBridge`](lean/KneserPoulsenHigherLiftSystems/KphBridge.lean) |
| 纯 Mathlib（无条件） | 任意有限球数、任意非负半径：Gram 差半正定（含全部公共相似比 $`0 \le c \le 1`$ 与秩 $`\le 1`$） | [`KphSimilarity`](lean/KneserPoulsenHigherLiftSystems/KphSimilarity.lean), [`KphSpectral`](lean/KneserPoulsenHigherLiftSystems/KphSpectral.lean), [`KphRankOne`](lean/KneserPoulsenHigherLiftSystems/KphRankOne.lean) |
| 纯 Mathlib（无条件） | 任意有限球数与任意正半径：逐对非均匀距离比 $`\le 1/(256 \cdot 8^d)`$ 时并集与交集比较同时成立 | [`KphUniform`](lean/KneserPoulsenHigherLiftSystems/KphUniform.lean) |
| 纯 Mathlib（无条件） | **三维九球单墙反例**：全部偶数提升 $`k = 2m \ge 4`$ 上单墙 $`m`$ 阶导数严格为负而实际总增益同阶导数严格为正；原始 $`k=5`$ 存在合法半径下负三阶差分 | [`KphTotal`](lean/KneserPoulsenHigherLiftSystems/KphTotal.lean), [`KphArea`](lean/KneserPoulsenHigherLiftSystems/KphArea.lean) |
| 纯 Mathlib（无条件） | 有限高斯混合全部正整数幂积分比较与升维硬球矩不等式 | [`KphGaussian`](lean/KneserPoulsenHigherLiftSystems/KphGaussian.lean), [`KphMoments`](lean/KneserPoulsenHigherLiftSystems/KphMoments.lean) |
| 显式接口（分析输入） | 接受积分形式第一变分假设的降维汇编（上述无条件定理均不调用该接口） | [`KphInterfaces`](lean/KneserPoulsenHigherLiftSystems/KphInterfaces.lean), [`KphAssembly`](lean/KneserPoulsenHigherLiftSystems/KphAssembly.lean), [`KphDescent`](lean/KneserPoulsenHigherLiftSystems/KphDescent.lean) |

**公开边界说明 / Scope note**：一般 $`N \ge d+6`$（无附加秩或收缩比条件）的 Kneser–Poulsen 猜想仍开放；本目录仅归档上述已验证定理与单墙反例。

## 核验 / Verification

固定于 `leanprover/lean4:v4.36.0` 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（`autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false`、`warningAsError = true`）。完整日志见 `scripts/` 下构建、导出与六内核报告。

## 许可证 / License

Apache-2.0（见根目录 [`LICENSE`](../LICENSE)）。
