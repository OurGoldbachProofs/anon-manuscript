# 特征零与无挠群环上的 Kaplansky 零因子与单位问题 / Kaplansky Zero-Divisor and Unit Problems for Characteristic-Zero and Torsion-Free Group Rings

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 无条件纯 Mathlib 单库（`KaplanskyCharZeroAndTorsionFreeGroupRings`）：54 文件 / 3,138 行 / 0 `open` / 590 项标准公理声明 / 6/6 独立内核 ACCEPT / Unconditional pure-Mathlib Lean 4.36.0 single-library formalization: 54 files, 3,138 lines, 0 `open`, 590 standard-axiom declarations, 6/6 independent kernels ACCEPTED**

[KaplanskyCharZeroAndTorsionFreeGroupRings 入口](lean/KaplanskyCharZeroAndTorsionFreeGroupRings.lean) · [验证日志](scripts/kaplansky_char_zero_and_torsion_free_group_rings_verify.log) · [工程配置 / Lakefile](lakefile.toml)

> **文献归属与范围 / Literature Attribution and Scope**: 特征零无挠群环上的一般 Kaplansky 零因子猜想仍然开放；特征零单位猜想已由 `O'Neill & Astra (2026-11-27)` 与 Bartholdi–Mikhailov（`arXiv:2612.05945v1`）在 $`\mathbb{Z}[P]`$ 上以 1,087 项单位反证（该 1,087 项单位及 Murray 的 $`p=3,5`$ 单位在独立脚本层核验，不在 Lean 内形式化）。本工具包不对 Gardam（`arXiv:2102.11818`）、Murray（`arXiv:2106.02147`）、Ivanov（`arXiv:2610.17662`）、Mghirbi–Douglas（`arXiv:2611.04599`）、Lee–Miasnikov（`arXiv:2612.02155v1`）、Bunina–Miasnikov–Muliarchyk（`arXiv:2612.29630v1`）或任何正特征零因子反例声明优先权；16 维除环局部化与 $`\mathbb{C}[P]`$ 证明位于自然语言论证层。

## 主要结果 / Main results

全部 `54` 份 `.lean` 模块（`3,138` 行，单文件上限 `92` 行，全局 **`0 open`**、`4/4` 严格编译选项、零外部 `Prop` 接口与零自定义公理）在 Lean `4.36.0`（Mathlib `fc4f59e5`）下以 `warningAsError = true` 编译通过：`54/54` `leanchecker -v` 与 `--fresh` PASS（`108` 次核验），`590/590` 唯一声明（含 `359` 项命名声明 / `272` 条定理及 `231` 项生成声明）仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，**6/6 独立内核 ACCEPT**（`20,423` / `20,422 --verified`），[日志](scripts/kaplansky_char_zero_and_torsion_free_group_rings_verify.log)。

- **Promislow 群 $`P`$ 的纯 Mathlib 完全分离**：
  - `presentationP`、`KzdPromislow.torsionFree`、`noSection`（$`P`$ 非分裂）；
  - **`KzdPromislow.binaryDomain`**、**`KzdPromislow.integralDomain`**、**`KzdPromislow.rationalDomain`** 与 **`KzdPromislow.separation`**：在纯 Mathlib 内证明 $`\mathbb{F}_2[P]`$、$`\mathbb{Z}[P]`$、$`\mathbb{Q}[P]`$ 均为整环/无零因子环，并给出 Gardam 在 $`\mathbb{F}_2[P]`$ 中的 21 项非平凡单位；
  - `gardamNoFour` / `gardamNoEight`（纯内核 `decide +kernel` 排除模 4、模 8 提升，均经 6/6 内核验收）。
- **特征零迹正定性、直接有限性与 UP/TUP 层级**：
  - `traceSquares`、`energyPos`、`rationalPositive`、`projectionTrace`、`idempotentTrace`、`rationalIdempotentTrace`、`directlyFinite`、`rationalDirect`、`complexDirect`；
  - `selfAdjointReduction`、`normalReduction`、`involutionPair`（明确指出仅凭正定迹不足以直接排除自伴零因子）；
  - `domainUP`、`unitTUP`、`groupUPtoTUP`、`leftOrderTUP`、`rightOrderTUP`、`abelianTUP`、`freeUP`、`freeTUP`。
- **正特征到特征零的射流提升与平面秩 Type-A 壁垒**：
  - `planeZero`、`rootSurvives`、`signedCarry`、`pencilRigid`、`weightedJetWall`、`unweightedWall`、`jetCriterion`、`jetScalarWall`、`gaussianReduction`、`gaussianNoLift`、`liftEquation`、`liftedResidue`、`liftedNonzero`、`allPowers`、`tangentSurjective`。

## 研究背景与证明方法 / Context and proof method

随着正特征下 Kaplansky 零因子猜想在 2026 年相继被反证（并由 Lee–Miasnikov `arXiv:2612.02155v1` 与 Bunina–Miasnikov–Muliarchyk `arXiv:2612.29630v1` 界定随机双曲群的 Strong Atiyah 范围），以及特征零单位猜想在 $`\mathbb{Z}[P]`$ 上被反证，核心问题集中在如何区分 $`P \in \mathrm{KLM} \cap \mathcal{C}`$ 与非 KLM 正特征反例模型，并精确刻画固定支集模 $`p^k`$ 射流提升的阻碍。本工具包在纯 Mathlib 中完整形式化 $`P`$ 的无挠性、无零因子分离、特征零迹与 UP/TUP 框架以及提升壁垒。

## 构建与核验 / Build and verification

- 工具链固定为 `leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)），Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 [`lake-manifest.json`](lake-manifest.json)）。
- 标准复现命令：`lake build KaplanskyCharZeroAndTorsionFreeGroupRings`（`warningAsError = true`），完整构建、公理检查与 `leanchecker -v` / 6 内核验收输出见 [`scripts/kaplansky_char_zero_and_torsion_free_group_rings_verify.log`](scripts/kaplansky_char_zero_and_torsion_free_group_rings_verify.log)。

## 提交与贡献 / Contributions and milestones

- **2026-12-28（初始交付 100% 无条件 6 内核 [`KaplanskyCharZeroAndTorsionFreeGroupRings`](lean/KaplanskyCharZeroAndTorsionFreeGroupRings.lean) / Initial 100%-unconditional 6-kernel release）**：新增 `54` 份 `.lean` 模块（`3,138` 行 / `0 open` / `590/590` 唯一声明标准公理 / `54/54` `leanchecker -v` 与 `--fresh` PASS / **6/6 独立内核 ACCEPT `20,423`/`20,422 --verified`**，[日志](scripts/kaplansky_char_zero_and_torsion_free_group_rings_verify.log)），完成 Promislow 群 $`P`$ 的 $`\mathbb{Q}[P], \mathbb{Z}[P], \mathbb{F}_2[P]`$ 无零因子与 Gardam 单位分离、`gardamNoFour`/`gardamNoEight` 模提升排除、特征零迹/直接有限性与 UP/TUP 层级，以及正特征射流提升壁垒。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
