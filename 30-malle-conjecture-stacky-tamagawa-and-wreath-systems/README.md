# Malle 猜想、栈式 Tamagawa 常数与圈积纤维跳变系统 / Malle's Conjecture, Stacky Tamagawa Constants, and Wreath-Product Fiber-Jump Systems

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 无条件纯 Mathlib 单库（`MalleConjectureAndStackyTamagawaSystems`）：113 文件 / 4,392 行 / 0 `open` / 564 项标准公理声明 / 6/6 独立内核 ACCEPT / Unconditional pure-Mathlib Lean 4.36.0 single-library formalization: 113 files, 4,392 lines, 0 `open`, 564 standard-axiom declarations, 6/6 independent kernels ACCEPTED**

[MalleConjectureAndStackyTamagawaSystems 入口](lean/MalleConjectureAndStackyTamagawaSystems.lean) · [接口模块](lean/MalleConjectureAndStackyTamagawaSystems/MstInterfaces.lean) · [验证日志](scripts/malle_conjecture_and_stacky_tamagawa_systems_verify.log) · [工程配置 / Lakefile](lakefile.toml)

> **范围与文献归属 / Scope and Literature Attribution**: 一般数域上的 Malle 猜想与一般栈式 Tamagawa 常数公式仍保持开放。本工具包严格区分 `[A]` 纯 Mathlib Lean 4.36.0 已证定理与 `[B/C]` 独立论文及重放脚本证据，不对外部预印本或既有定理声明优先权。

## 主要结果 / Main results

全部 `113` 份 `.lean` 模块（`1` 份根文件 `117` 行 + `112` 份 `Mst*.lean`，总计 `4,392` 行，单文件上限 `117` 行，全局 **`0 open`**、`4/4` 严格编译选项、零外部导入与零自定义公理，独立接口文件 `MstInterfaces.lean` 仅含 `import Mathlib`、`0 open` 与零自定义公理）在 Lean `4.36.0`（Mathlib `fc4f59e5`）下以 `warningAsError = true` 编译通过：`113/113` `leanchecker -v --fresh` PASS（含 `112` 子模块与字节一致的 `RootOnly`），`564/564` 导出声明（`409` 显式声明、`318/318` 证明体、含 `24` 项零公理声明）严格限于 `[propext, Classical.choice, Quot.sound]`，**6/6 独立内核 ACCEPT**（`59,907` / `59,906 --verified`），[日志](scripts/malle_conjecture_and_stacky_tamagawa_systems_verify.log)。

- **`[A]` 纯 Mathlib Lean 4.36.0 形式化核心（`0 open`）**：
  - **圈积返回置换指标与非中心极小元**：`permIndex_wreath`、`IsPermMinimum.not_mem_center`、`cyclicWreath_pgroup` 与 `cyclicWreath_prime_noncentral`。
  - **Klüners 6 次与一般稳定子纤维跳变充要判据**：`cyclicWreath_fiber_jump` 与 `klueners_permutation_jump`。
  - **分圆提升精确整除性与幂次对比**：`liftMaximum`、`allLiftDegrees`、`abelianPrimePower`、`abelianJump`、`fifthRootsComparison`（$`1 < 4`$）与 `thirdRootsComparison`（$`2 > 1`$）。
  - **局部驯顺栈式 Tamagawa 质量与循环底系数**：`classMassIndicator` 与 `cyclic_base_local_coefficient`。
  - **Grunwald–Wang 排除与奇模 8 次根中国剩余定理**：`eighthRootOdd` 与 `wangExclusion`。
  - **几何 Bogomolov 上闭链与支配极点转移**：显式 `512` 阶非零几何 Bogomolov $`\mathbb{Q}/\mathbb{Z}`$ 上闭链（`rationalBogomolov`、`liftedOrderTwo`）以及 `wreathPole`、`stackTransfer`。

- **`[B/C]` 独立论文与重放脚本证据（未在 Lean 内形式化）**：
  - 扫描 `2..12` 次全部 `474` 个传递群（`35` 形式 / `31` 实现 / `4` 处无穷远阻塞：`12T19, 12T72, 12T73, 12T131`）、`2,395` 个 $`p`$-群作用（`1,966` 个非正则且 `0` 中心极小元）以及 `55,188` 对循环提升网格。
  - 独立文献核查记录了 `arXiv:2606.04983v1` 注记 `4.19`（满射局部化反例）与例 `7.2`（$`a=1 \to 1/2`$）、`arXiv:2412.04196v3` 猜想 `9.6` 分母 `[H:Z(H)]`，以及 `arXiv:2502.04261v2` 的额外二进因子。

## 研究背景与证明方法 / Context and proof method

在圈积 $`H \wr P`$ 与叠/栈式局部质量的研究中，非中心极小指标元与单位根提升引发的纤维跳变决定了 Malle 猜想主项对数幂次与 Tamagawa 局部因子是否发生偏离。本库在纯 Mathlib 中将返回置换指标、稳定子纤维跳变充要条件、分圆提升整除极值、局部驯顺质量指示、Grunwald–Wang 排除以及显式 `512` 阶上闭链统一为可独立内核重放的有限与代数定理，并与数值普查及文献勘误分层呈现。

## 构建与核验 / Build and verification

- 工具链固定为 `leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)），Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 [`lake-manifest.json`](lake-manifest.json)）。
- 标准复现命令：`lake build MalleConjectureAndStackyTamagawaSystems`（`warningAsError = true`），完整构建、公理检查与 `leanchecker -v --fresh` / 6 内核验收输出见 [`scripts/malle_conjecture_and_stacky_tamagawa_systems_verify.log`](scripts/malle_conjecture_and_stacky_tamagawa_systems_verify.log)。

## 提交与贡献 / Contributions and milestones

- **2026-12-28（初始交付 100% 无条件 6 内核 [`MalleConjectureAndStackyTamagawaSystems`](lean/MalleConjectureAndStackyTamagawaSystems.lean) / Initial 100%-unconditional 6-kernel release）**：新增 `113` 份 `.lean` 模块（`4,392` 行 / `0 open` / `564/564` 导出声明标准公理 / `113/113` `leanchecker -v --fresh` PASS / **6/6 独立内核 ACCEPT `59,907`/`59,906 --verified`**，[日志](scripts/malle_conjecture_and_stacky_tamagawa_systems_verify.log)），涵盖圈积指标与非中心极小元、Klüners 纤维跳变、分圆提升整除性、局部驯顺栈式 Tamagawa 质量、Grunwald–Wang 排除、512 阶 Bogomolov 上闭链与支配极点转移。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
