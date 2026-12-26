# 联立椭圆曲线、高亏格超椭圆曲线与 Cassels–Tate 短素数扭 / Simultaneous Elliptic, Higher-Genus Hyperelliptic, and Cassels–Tate Short Prime Twists

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 三库形式化（`CasselsTateHyperelliptic` + `TwistCompatibility` v3 + `SelmerDescent` v3）：344 文件 / 36,532 行 / 2,356 条命名定理与引理 / Three-library Lean 4.36.0 formalization (`CasselsTateHyperelliptic` + `TwistCompatibility` v3 + `SelmerDescent` v3): 344 files, 36,532 lines, 2,356 named theorems and lemmas**

[CasselsTateHyperelliptic 入口](lean/CasselsTateHyperelliptic.lean) · [TwistCompatibility 入口](lean/TwistCompatibility.lean) · [DescentAudit 入口](lean/DescentAudit.lean) · [CasselsTate 日志](scripts/lean_verify.log) · [TwistCompatibility 构建日志](scripts/twist_compatibility_verify.log) · [TwistCompatibility 内核日志](scripts/twist_compatibility_6kernel.log) · [SelmerDescent v1 日志](scripts/selmer_descent_verify.log) · [SelmerDescent v2 日志](scripts/selmer_descent_v2_verify.log) · [SelmerDescent v3 日志](scripts/selmer_descent_v3_verify.log) · [工程配置 / Lakefile](lakefile.toml)

本轻量化 Lean 4.36.0 工具包收拢**全二扭 Cassels–Tate 配对二分**、**同余数 32-下降壁垒**、**任意算术级数（$`8 \nmid Q`$）普适短素数扭**以及**全体亏格 $`g \ge 2`$ 超椭圆曲线全二扭分类**（`CasselsTateHyperelliptic`：`Weil`、`Surplus`、`Pencil`、`Generic`、`Border`，6 文件 / 751 行 / 46 条定理与引理，`warningAsError = true`，5/5 `leanchecker -v` 通过，46/46 公理严格限于 `[propext, Classical.choice, Quot.sound]`）。后续联立椭圆曲线扭与高亏格 `TwistCompatibility` 进展将原地追加至本目录。

This lightweight Lean 4.36.0 tool package collects results on **universal full-2-torsion Cassels–Tate splitting**, the **congruent-number 32-descent wall**, **arbitrary arithmetic-progression ($`8 \nmid Q`$) universal short prime twists**, and the **complete all-genus $`g \ge 2`$ hyperelliptic full-2-torsion classification** (`CasselsTateHyperelliptic`: `Weil`, `Surplus`, `Pencil`, `Generic`, `Border`; 6 files / 751 lines / 46 theorems and lemmas, `warningAsError = true`, 5/5 `leanchecker -v` PASS, 46/46 axioms strictly within `[propext, Classical.choice, Quot.sound]`). Subsequent simultaneous elliptic and higher-genus twist developments will be consolidated in place here.

## 主要结果 / Main results

| 模块 / Module | 核心 Lean 4.36.0 内容 / Core Verified Theorems |
| --- | --- |
| [`Weil`](lean/CasselsTateHyperelliptic/Weil.lean) | 全二扭超椭圆曲线奇割直和分解（`odd_cut`）、对合与各向同性配对（`involution`, `isotropic`）、奇亏格满配对对合像维数 $`g - (g \bmod 2)`$（`pair_image`, `pair_kernel`, `pair_dim`）与 `ct_two` / Odd-cut direct-sum decomposition, involution & isotropic pairings, odd-genus full-pairing image dimension $`g - (g \bmod 2)`$, and `ct_two` |
| [`Surplus`](lean/CasselsTateHyperelliptic/Surplus.lean) | 局部 Selmer 盈余与同余/算术级数短素数扭转移代数 / Local Selmer surplus & arithmetic-progression twist transfer algebra |
| [`Pencil`](lean/CasselsTateHyperelliptic/Pencil.lean) | 特征 2 线性束与二元下降选择界 / Characteristic-2 pencil & binary descent selection bounds |
| [`Generic`](lean/CasselsTateHyperelliptic/Generic.lean) | 通用满秩与带边子式判据 / Generic full-rank & bordered-minor criteria |
| [`Border`](lean/CasselsTateHyperelliptic/Border.lean) | 奇亏格 / 高亏格边界不可能性与同步秩 3 障碍 / Odd/higher-genus boundary obstructions & rank-3 descent failures |
| [`TwistCompatibility`](lean/TwistCompatibility.lean)（185 文件 / 18,738 行 / 1,099 条命名定理） | **旗舰联立椭圆与亏格 2 相容性库**：`Upstream/`（26）、`Transfer/`（3）、`Elliptic/`（85）、`Genus2/`（60）。椭圆部分覆盖 `Ports.{twoOutput,line}`、$`\mathbb{F}_2^8`$ 全部 2,295 个 4 维各向同性子空间双射 `Boundary.complete` + 2,187 项检验、`Normalized.Curve.{five,two,three,redei,simultaneous}`、`linearSDR`、`Sharp`、`two_new_primes` 与 `star_all_primes`；亏格 2 部分覆盖 `reduction`、`Dyadic.decomposition`、`Greedy`、`Minors.{exact_minimum,principalCoefficient,Branch.{zero_iff,one_iff}}`（含 $`\forall j, A_{jj}=0`$ 精确修正与反例 `Refinement.{rank_one,rank_two}`）、`SquareClass.all_tables`、`CurveH.{all_coprime,signed_prime,every_prime}` 与 `G`/`F` $`\mathbb{F}_4`$ 满秩见证。**验证边界**：185/185 `.olean` `leanchecker -v` 通过、1,099/1,099 公理严格限于标准公理；外部 5 内核（`leanchecker-paranoid`、`lean4lean`、`nanoda_bin`、`con-leche`、`con-ron`）对 NDJSON **1,099/1,099** 通过，NDJSON 版 `leanchecker` 通过 1,097/1,099（`Curve.redei` 与 `Curve.simultaneous` 在 180s NDJSON 超时，但均在 `.olean` `leanchecker -v` 通过） / **Flagship simultaneous elliptic & genus-2 compatibility library** (`185` files / `18,738` lines / `1,099` named thms, `185/185` `.olean` `leanchecker -v`, `1,099/1,099` standard axioms, `5/5` external kernels `1,099/1,099` on NDJSON, NDJSON `leanchecker` `1,097/1,099` with `Curve.redei`/`Curve.simultaneous` passing `.olean` replay) |

## 研究背景与证明方法 / Context and proof method

在具有完全有理 2-扭的椭圆曲线与高亏格超椭圆曲线族中，本模块将局部 Cassels–Tate 双线性配对与偶/奇割森林秩分解统一编码为特征 2 矩阵束与各向同性配对代数，从而与高维二元下降无缝对接。

For full-2-torsion elliptic and higher-genus hyperelliptic curves, this package encodes local Cassels–Tate bilinear pairings and even/odd-cut forest rank decompositions as characteristic-2 matrix pencils and isotropic-pairing algebra, interfacing directly with binary descent.

## 构建与核验 / Build and verification

依赖固定于 `lean-toolchain`（`leanprover/lean4:v4.36.0`）与 `lake-manifest.json`（Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），全局开启 `autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false` 与 `warningAsError = true`。

```bash
cd 24-simultaneous-elliptic-higher-genus-and-cassels-tate-twists
lake build CasselsTateHyperelliptic --no-ansi
```

完整构建、`leanchecker -v`（5/5 PASS）与公理审计记录见 [`scripts/lean_verify.log`](scripts/lean_verify.log)。

Full build, per-module `leanchecker -v` (5/5 PASS), and axiom audit logs are recorded in [`scripts/lean_verify.log`](scripts/lean_verify.log).

## 提交与贡献 / Contributions and milestones

- **2026-12-26（初始轻量 Lean 占坑 / Initial lightweight Lean release）**：入库 `CasselsTateHyperelliptic`（6 文件 / 751 行 / 46 条定理与引理，`warningAsError = true`，5/5 `leanchecker -v` PASS，46/46 标准公理）。
- **2026-12-26 (Initial lightweight Lean release)**: Published `CasselsTateHyperelliptic` (6 files / 751 lines / 46 theorems and lemmas, `warningAsError = true`, 5/5 `leanchecker -v` PASS, 46/46 standard axioms).
- **2026-12-26（原地追加旗舰 185 文件 `TwistCompatibility` / In-place addition of flagship 185-file `TwistCompatibility`）**：合入 `TwistCompatibility`（185 文件 / 18,738 行 / 1,099 条命名定理，`warningAsError = true`，185/185 `leanchecker -v` PASS，1,099/1,099 标准公理，5/5 外部内核对 NDJSON 1,099/1,099 通过，[构建日志](scripts/twist_compatibility_verify.log) · [内核日志](scripts/twist_compatibility_6kernel.log)）；`#24` 现为 **191 文件 / 19,489 行 / 1,145 条命名定理与引理**。
- **2026-12-26（原地追加 6 内核 `SelmerDescent` / In-place addition of 6-kernel `SelmerDescent`）**：合入 `DescentAudit` 与 `SelmerDescent`（13 文件 / 1,785 行 / 94 条命名证明，含 7 个新增模块 `Switching`, `Cocycle`, `Spectrum`, `Parity`, `Proportion`, `Forest`, `Dyadic`；18,276 jobs，`warningAsError = true`，13/13 `leanchecker -v` PASS，140/140 标准公理，**6/6 独立内核验收全部 3 个依赖闭包**，[日志](scripts/selmer_descent_verify.log)）：覆盖同步 CT 变动律、$`s=4`$ CT 秩谱（$`\{0,4\}`$ 经 Pfaffian 唯一排除）、同余数 8-下降精确判据 `8 ∣ T ⇔ (16 ∣ h_q ↔ q ≡ 1 mod 16)` 与全亏格 $`g \ge 2`$ 双奇坏素数极小强制；`#24` 现为 **204 文件 / 21,274 行 / 1,239 条命名定理与引理**。
- **2026-12-26（原地升级旗舰全库 6 内核 `TwistCompatibility` v2 / In-place full-library 6-kernel `TwistCompatibility` v2 upgrade）**：新增 **67 个模块 / 7,338 行 / 574 条命名定理**（`TwistCompatibility` 总计 **252 文件 / 26,143 行 / 1,673 条命名定理 + 328 项新定义**，`lake --wfail build` 18,754 jobs 零警告，68/68 `leanchecker -v` PASS，1,673/1,673 定理 + 328/328 定义严格标准公理，**全库 6/6 独立内核验收 `85,480` decls `--verified`**，[构建日志](scripts/twist_compatibility_v2_verify.log) · [新增 574 定理 6 内核](scripts/twist_compatibility_v2_6kernel_new.log) · [全库 2,001 项 6 内核](scripts/twist_compatibility_v2_6kernel_full.log)）：完整亏格 2 奇簇树分类（`Genus2/Local` +36）、曲线 `D, F, G, F_193` 全素数下界与 `CurveD.birational`（`Genus2/Family` +12）、满+单 2-扭混合比例与 `A=4849847` 九维障碍（`Elliptic/Mixed` +18）及联立无平方界 $`1+\sqrt{3}`$（`Elliptic/JointBound`）；`#24` 现为 **271 文件 / 28,612 行 / 1,813 条命名定理与引理**。
- **2026-12-26（原地升级 6 内核 `SelmerDescent` v2 / In-place 6-kernel `SelmerDescent` v2 upgrade）**：`13 → 20` 模块 / `2,731` 行 / `156` 条命名证明（+7 新模块：`Intervals`, `Realization`, `Flags`, `Joint`, `Elimination`, `OrbitSign`, `Specialization`；20/20 `leanchecker -v` PASS，202/202 公理行严格标准，**30/30 独立内核验收覆盖全部 5 个依赖闭包**，[日志](scripts/selmer_descent_v2_verify.log)）：同余数模 16 精确判据 **`T ≡ H/2 - F + 8(y+δ) mod 16`**、一般偶秩谱连续偶区间（全部 10 条 `s=6` 证书，`min k=2/4`）、三曲线 `1/8` 与偶奇偶锁定、亏格 2 **`min k_C = 3`** 及亏格 3 二进 **`20/24`** 辛轨道 `t=0` 轨迹刻画；`#24` 现为 **278 文件 / 29,558 行 / 1,875 条命名定理与引理**。
- **2026-12-26（原地升级 6 内核 `SelmerDescent` v3 / In-place 6-kernel `SelmerDescent` v3 upgrade）**：`20 → 30` 模块 / `3,918` 行 / `233` 条命名证明（+10 新模块：`Classification`, `Graph`, `Marked`, `NonConstant`, `OrbitCount`, `Planes`, `Projection`, `Quartic`, `Rigidity`, `Summand`；30/30 `leanchecker -v` PASS，279/279 公理行严格标准，**48/48 独立内核验收覆盖全部 8 个依赖闭包**，[日志](scripts/selmer_descent_v3_verify.log)）：全亏格 $`g \ge 1`$ $`\mathbb{Q}_2`$ 二进精确 `t=0` 定理（$`\binom{g+3}{3}`$ 轨道）、亏格 2 **`min k_J = 2`**、真实秩 4 仿射 $`\mathbb{F}_4`$ 分支反例、分支 9 **`16 ∣ T ⇔ P(q) ≡ ±1 (16)`** 与 `L_6`（`[L_6:Q]=2^{27}`）壁垒；`#24` 现为 **288 文件 / 30,745 行 / 1,952 条命名定理与引理**。
- **2026-12-26（原地升级旗舰全库 6 内核 `TwistCompatibility` v3 / In-place full-library 6-kernel `TwistCompatibility` v3 upgrade）**：新增 **56 个模块 / 5,787 行 / 404 条命名定理 / 217 项新定义**（`TwistCompatibility` 总计 **308 文件 / 31,986 行 / 2,077 条命名定理**，`lake --wfail build` 18,866 jobs 零警告，57/57 `leanchecker -v` PASS，2,294/2,294 严格标准公理，**全库 6/6 独立内核验收 `87,466` decls `--verified`**，[构建日志](scripts/twist_compatibility_v3_verify.log) · [新增 404 定理 6 内核](scripts/twist_compatibility_v3_6kernel_new.log) · [全库 2,294 项 6 内核](scripts/twist_compatibility_v3_6kernel_full.log)）：56 型二进矩阵表与 100,352 组两两比较、Rédei 奇互素交界、超度量簇树与曲线 `H` 双椭圆商同源、曲线 `H` 模 2 奇偶比较、2 素因式分解 Lagrangian 正规形及 `F_4` 满块见证与任意 `m` 解耦 `F` 块；`#24` 现为 **344 文件 / 36,532 行 / 2,356 条命名定理与引理**。
- **2026-12-26（原地升级 6 内核 `SelmerDescent` v4 / In-place 6-kernel `SelmerDescent` v4 upgrade）**：`30 → 33` 模块 / `4,181` 行 / `254` 条命名证明（+3 新模块：`Conjugacy`, `Octic`, `Transfer`；33/33 `leanchecker -v` PASS，300/300 公理行严格标准，**54/54 独立内核验收覆盖全部 9 个依赖闭包**，[日志](scripts/selmer_descent_v4_verify.log)）：全 3 层 `ℚ_2` 二进 Kummer 轨道（`g=1: 26/26`, **`g=2: 725/7,372`**）、**双仿射 `𝔽_4` 量词全解**、分支 9 `L_6`/`L_7` 与八次 `32 ∣ T ⇔ 17^{b_*} P ≡ ±1 (32)`、`g=3` `1≤min k_J≤3, 4≤min k_C≤5`；`#24` 现为 **347 份 Lean 源码**。
- **2026-12-26（原地升级 6 内核 `SelmerDescent` v5 / In-place 6-kernel `SelmerDescent` v5 upgrade）**：`33 → 36` 模块 / `4,423` 行 / `279` 条唯一命名证明（+3 新模块：`Inertia`, `Semidihedral`, `Sixteenth`；36/36 `leanchecker -v` PASS，279/279 标准公理，**11/11 闭包 = 66/66 独立内核验收**，[日志](scripts/selmer_descent_v5_verify.log)）：完整 `g=2` 3 层二进精确 `iff`（`317` 组 `≤2` 次系统精确覆盖 `725` 轨道 / `355,125` 标记像）、`g=3` `k_J=1` 排除 `p=5` 与 `k_C=4` 关联表缩减 **`49 → 5`**、分支 9 导子 64 判据 **`64 ∣ T ⇔ 33^{∑h_x} 17^{∑b_x} P ≡ ±1 (64)`**（368/368 素数）及 `E_{16}` 模 8 自旋碰撞；`#24` 现为 **350 份 Lean 源码**。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
