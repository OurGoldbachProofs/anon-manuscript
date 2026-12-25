# 联立椭圆曲线、高亏格超椭圆曲线与 Cassels–Tate 短素数扭 / Simultaneous Elliptic, Higher-Genus Hyperelliptic, and Cassels–Tate Short Prime Twists

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 形式化（`CasselsTateHyperelliptic`）：6 文件 / 751 行 / 46 条定理与引理 / 5/5 `leanchecker -v` 通过 / Lean 4.36.0 formalization (`CasselsTateHyperelliptic`): 6 files, 751 lines, 46 theorems and lemmas, 5/5 `leanchecker -v` PASS**

[Lean 4.36.0 入口 / Lean entry](lean/CasselsTateHyperelliptic.lean) · [核心模块 / Core modules](lean/CasselsTateHyperelliptic/) · [构建与公理日志 / Build log](scripts/lean_verify.log) · [工程配置 / Lakefile](lakefile.toml)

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

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续原地补充。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full manuscript (`paper/`) will be added in place in a subsequent update. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
