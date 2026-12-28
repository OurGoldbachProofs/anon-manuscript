# 特征零三维 Zariski 消去问题：LND/Makar-Limanov、正特征与高维反例及降维壁垒 / Characteristic-Zero Dimension-3 Zariski Cancellation: LND/Makar-Limanov, Positive-Characteristic & Higher-Dimensional Counterexamples, and Compression Walls

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 无条件纯 Mathlib 单库（`ZariskiCancellationCharZeroDimThree`）：267 文件 / 14,729 行 / 0 `open` / 1,342 项标准公理声明 / 6/6 独立内核 ACCEPT / Unconditional pure-Mathlib Lean 4.36.0 single-library formalization: 267 files, 14,729 lines, 0 `open`, 1,342 standard-axiom declarations, 6/6 independent kernels ACCEPTED**

[ZariskiCancellationCharZeroDimThree 入口](lean/ZariskiCancellationCharZeroDimThree.lean) · [验证日志](scripts/zariski_cancellation_char_zero_dim_three_verify.log) · [工程配置 / Lakefile](lakefile.toml)

> **文献归属与范围 / Literature Attribution and Scope**: 特征零三维 Zariski 消去问题仍然开放（与 Asok–Dubouloz–Wendt–Wittich `arXiv:2612.13509v1` §2.8 一致）。本工具包完整审计 Michael Chitayat（`arXiv:2611.38340v1`）与 2026 年 9 月 23 日特征零 $`n \ge 4`$ 反例的完整非同构链（该非同构链在论文层审计完成，本库形式化其全 $`m`$ 柱面同构、Bézout 主化与过滤阻碍核心），并独立形式化 Neena Gupta（`arXiv:1208.0483` / `1309.1368`）在任意特征 `2` 域上的三维反例。两条无限次特征零三维降维排除（基于 `40,353,607` 项精确计数）位于论文与独立核验脚本层，不对任何外部证伪或既有定理声明优先权。

## 主要结果 / Main results

全部 `267` 份 `.lean` 模块（`14,729` 行，单文件上限 `132` 行，全局 **`0 open`**、`4/4` 严格编译选项、零外部 `Prop` 接口与零自定义公理）在 Lean `4.36.0`（Mathlib `fc4f59e5`）下以 `warningAsError = true` 编译通过：`267/267` `leanchecker -v --fresh` PASS，`1,342/1,342` 命名声明（含 `1,049/1,049` 证明体）仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，**6/6 独立内核 ACCEPT**（`29,787` / `29,786 --verified`），[日志](scripts/zariski_cancellation_char_zero_dim_three_verify.log)。

- **局部幂零导子（LND）与 $`\mathbb{G}_a`$-作用（`IsExpMap`）完整理论**：
  - 构造性切片定理 `sliceEquiv : A ≃ₐ[k] Polynomial (lndKer D)`（无需整环假设）、`lndExpEquiv`、`ML_eq_ML_exp`、`DK_eq_DK_exp`（特征零）及 `ML_ne_ML_exp_positive`（正特征下 $`\partial_i^p = 0`$ 导致 `ML` 与 `ML_exp` 分离）。
- **Abhyankar–Eakin–Heinzer 一维与任意秩稳定消去**：
  - `aeh_cancellation` 与 `aeh_stable_cancellation`（对任意域 $`k`$ 与任意有限秩 $`r`$，$`A^{[r]} \simeq_k k^{[1+r]} \implies A \simeq_k k^{[1]}`$，无需 Lüroth 或完美域假设）。
- **Danielewski 非消去与不变量判据反例**：
  - `Danielewski.noncancellation`（特征零下 $`A_1[T] \simeq A_2[T]`$ 但 $`A_1 \not\simeq A_2`$）及 `Danielewski.cylinder_countermodel`（非多项式环 $`A_2[T]`$ 上 `ML = ⊥ ∧ DK = ⊤`）。
- **Neena Gupta 特征 `2` 三维反例与 Koras–Russell 三维簇**：
  - `Asanuma.gupta_counterexample` 与 `cancellation_fails_two`（任意特征 `2` 域上 $`x^2 y = z^4 + t + t^6`$ 满足 $`A[W] \simeq k[X_1,\dots,X_4]`$ 且 $`x \in \mathrm{ML}_{\mathrm{exp}}(A)`$）；
  - `Rees.russell_ML`（$`= k[x]`$）、`Rees.russell_nonpolynomial`、`cubic_cylinder_invariants`（`ML = ⊥ ∧ DK = ⊤`）及 `aeh_cubic_no_binary`。
- **Chitayat / 2026-09 特征零高维柱面与刚性核心及三维降维壁垒**：
  - `Stable.chitayatCylinder k n`（任意交换环与任意 $`m=n+1\ge 1`$）、`Stable.fourfoldCylinder`、`Stable.principalIdeal`（双向 Bézout 主化）与 `chitayat_filtered_obstruction`；
  - `cancellation_iff_binary`、`res_coordinate_pair`、`gupta_char_zero_rigidity`、`Compression.drop_zero` 与 `Compression.drop_preserving`。

## 研究背景与证明方法 / Context and proof method

随着特征零 $`n \ge 4`$ 的 Zariski 消去问题在 2026 年秋被反证，特征零三维（$`n = 3`$）成为该问题唯一尚未解决的维数。本工具包在纯 Mathlib 中统一形式化 LND / $`\mathbb{G}_a`$-作用切片理论、AEH 任意秩稳定消去、Danielewski / Gupta（特征 `2`）/ Koras–Russell 经典分离与 2026 年高维反例的核心柱面与过滤阻碍结构，并刻画正特征与高维构造向特征零三维压缩时的精确阻碍。

## 构建与核验 / Build and verification

- 工具链固定为 `leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)），Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 [`lake-manifest.json`](lake-manifest.json)）。
- 标准复现命令：`lake build ZariskiCancellationCharZeroDimThree`（`warningAsError = true`），完整构建、公理检查与 `leanchecker -v --fresh` / 6 内核验收输出见 [`scripts/zariski_cancellation_char_zero_dim_three_verify.log`](scripts/zariski_cancellation_char_zero_dim_three_verify.log)。

## 提交与贡献 / Contributions and milestones

- **2026-12-28（初始交付 100% 无条件 6 内核 [`ZariskiCancellationCharZeroDimThree`](lean/ZariskiCancellationCharZeroDimThree.lean) / Initial 100%-unconditional 6-kernel release）**：新增 `267` 份 `.lean` 模块（`14,729` 行 / `0 open` / `1,342/1,342` 命名声明标准公理 / `267/267` `leanchecker -v --fresh` PASS / **6/6 独立内核 ACCEPT `29,787`/`29,786 --verified`**，[日志](scripts/zariski_cancellation_char_zero_dim_three_verify.log)），完整覆盖 LND 与 $`\mathbb{G}_a`$-作用、AEH 稳定消去、Danielewski、Gupta 特征 `2` 三维反例、Koras–Russell 与 2026 年特征零 $`n \ge 4`$ 反例柱面/主化/过滤阻碍核心及三维压缩壁垒。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
