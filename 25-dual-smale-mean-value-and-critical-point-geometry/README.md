# 对偶 Smale 均值猜想与临界点几何 / Dual Smale Mean Value Conjecture and Critical-Point Geometry

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 无条件纯 Mathlib 单库（`DualSmaleMeanValue`）：38 文件 / 5,491 行 / 202 项标准公理检查 / 6/6 独立内核 ACCEPT / Unconditional pure-Mathlib Lean 4.36.0 single-library formalization: 38 files, 5,491 lines, 202 standard-axiom declarations, 6/6 independent kernels ACCEPTED**

[DualSmaleMeanValue 入口](lean/DualSmaleMeanValue.lean) · [验证日志](scripts/dual_smale_mean_value_verify.log) · [工程配置 / Lakefile](lakefile.toml)

> **文献归属与范围 / Literature Attribution and Scope**: 本工具包不对 Teng Zhang（`hexagon:2612.03671v1`，声称全次数结论与等号刻画）、Bešević（`2611.01052` / `2611.01071` / `2611.01390`）或 Goel（`2611.01386v2` / `2611.01385v2`）声明任何优先权。一般 $`d = 11`$、全次数 $`c > 2/5`$ 与显式 $`d_0`$ 在本仓库中仍列为开放目标；本包记录的是 100% 无条件纯 Mathlib $`\mathbb{C}[X]`$ 核验的无穷族等号刻画、离群容忍区域结论与精确 Type-A 壁垒。

## 主要结果 / Main results

全部 `38` 份 `.lean` 模块（`5,491` 行，单文件上限 `347` 行，**零外部 `Prop` 黑盒、零 `sorry`/`admit`/`native_decide`/`Float`**）在 Lean `4.36.0`（Mathlib `fc4f59e5`）下以 `warningAsError = true` 编译通过：`38/38` `leanchecker -v` PASS（37 个子模块 + 独立根检查），`202/202` 声明仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，**6/6 独立内核 ACCEPT**（`lean4lean 60,864`、`con-leche`/`con-ron 60,863 --verified`、`nanoda`、`Lean default/paranoid`），[日志](scripts/dual_smale_mean_value_verify.log)。

- **无穷族与低次数锐利等号刻画**：`collinear`、`real_critical`、`supporting`、`bimodal_sharp`、`trinomial`、`binomial`、`low_degree`（$`d = 2, 3, 4`$）。
- **离群容忍区域与 $`d = 11`$ 覆盖**：`half_count`（$`\mathrm{mult}_z(P') \ge \lfloor (d-1)/2 \rfloor`$）、`block_real_threshold`、`cluster`、`degree_eleven_region` 与根定理 `eleven`。
- **Grace–Walsh–Szegő 与极化边界**：`grace_disk`、`grace_unique`、`polar_obstruction`、`diag n w` 在 $`\lvert w\rvert \le 1`$ 上无零点当且仅当 $`n \le 7`$（`NearestZero d ↔ 10 ≤ d`），以及单块实部判据当且仅当 $`n \le k+1`$。
- **Type-A 反例与矩/留数亏损**：
  - 在 $`d = 11`$ 处给出显式有理多项式 `pairPoly`、`triplePoly` 同时击穿前 2 与前 3 个最近临界点；
  - 对每个 $`d \in [11, 20]`$ 给出低重数反例 `nearest_mult_11..20`（$`3,3,4,4,4,5,5,5,6,6`$）及 `below_11..20`；
  - 量化无权 $`L^1/L^2`$ 矩亏损（$`2/9`$, $`8/81`$）与单留数亏损（$`2/15 < 1/3`$）。

## 研究背景与证明方法 / Context and proof method

对归一化复多项式 $`P(0)=0, P'(0)=1`$（次数 $`d\ge 2`$），对偶 Smale 均值猜想询问 $`\max_{P'(\zeta)=0}\lvert P(\zeta)/\zeta\rvert \ge 1/d`$。本工具包直接基于纯 Mathlib $`\mathbb{C}[X]`$ 形式化临界点几何、Grace–Walsh–Szegő 圆盘极化、精确有理多项式反例与 $`d=11..20`$ 低重数 Type-A 障碍，不依赖任何外部未形式化假设。

## 构建与核验 / Build and verification

- 工具链固定为 `leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)），Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 [`lake-manifest.json`](lake-manifest.json)）。
- 标准复现命令：`lake build DualSmaleMeanValue`（`warningAsError = true`），完整构建、公理检查与 `leanchecker -v` / 6 内核验收输出见 [`scripts/dual_smale_mean_value_verify.log`](scripts/dual_smale_mean_value_verify.log)。

## 提交与贡献 / Contributions and milestones

- **2026-12-27（初始交付 100% 无条件纯 Mathlib 6 内核 [`DualSmaleMeanValue`](lean/DualSmaleMeanValue.lean) / Initial 100%-unconditional pure-Mathlib 6-kernel release）**：新增 `38` 份 `.lean` 模块（`5,491` 行 / `202/202` 标准公理 / `38/38` `leanchecker -v` PASS / `261` 命名根 / **6/6 独立内核 ACCEPT `60,864`/`60,863 --verified`**，[日志](scripts/dual_smale_mean_value_verify.log)），涵盖无穷族锐利等号刻画、离群容忍区域（含 `eleven`）、GWS 与单块实部边界、$`d=11..20`$ 低重数 Type-A 反例与矩/留数亏损。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
