# 条件归约形式化 / Conditional Formal Reductions

[返回总览 / README.md](../README.md) · [LICENSE](../LICENSE)

## 主要结果 / Main results

本目录收录条件型复杂性-筛法形式化归约，与根目录独立定理旗舰明确区隔，每项均以显式类型假设列明全部前提并经 Lean 4.36.0 零公理审计。

This sub-collection separates conditional complexity-to-sieve formal reductions from standalone flagship theorems at the repository root. Every entry states all hypotheses explicitly and passes Lean 4.36.0 zero-custom-axiom auditing.

| 目录 / Folder | 核心结论 / Core result | Lean 4.36.0 审计 / Audit | 自评 / Tier |
| --- | --- | --- | --- |
| [11-rci-hardness-implies-goldbach-and-hl](11-rci-hardness-implies-goldbach-and-hl/) | 以有限集命中数守恒统一将粗糙合数不可区分性（`RCI`）与筛界假设归约至强哥德巴赫（`1+1`）、孪生素数、Polignac、Sophie Germain 及完整 Hardy–Littlewood 渐近极限 $`\rho \to 1`$，并证奇偶性对手下界 `NO-P-ADVERSARY` / Finite-ensemble hit conservation reducing rough-composite indistinguishability (`RCI`) plus sieve bounds to Strong Goldbach, Twin Primes, Polignac, Sophie Germain, full HL asymptotics $`\rho \to 1`$, and the parity adversary lower bound `NO-P-ADVERSARY` | [110 个审计声明（含 56 条定理） / 110 audited declarations (56 theorems)](11-rci-hardness-implies-goldbach-and-hl/lean/VerifyAll.lean) | A · 7.5 / 10 (L) |

## 研究背景与证明方法 / Context and proof method

`11` 通过粗糙合数条件化把缺失素数放大为 $`\Omega(1/\log H)`$ 区分优势，在 Lean 4.36.0 中将各类经典素数对猜想统一写成关于显式筛界与区分优势假设的机器校验归约。

Tool `11` amplifies missing prime pairs into an $`\Omega(1/\log H)`$ distinguishing advantage via rough-composite conditioning, unifying classical prime-pair conjectures as machine-checked Lean 4.36.0 reductions from explicit sieve and advantage hypotheses.

## 构建与核验 / Build and verification

远端 `moark` Lean 4.36.0 编译与 `#print axioms` 审计步骤见 [11 构建与核验](11-rci-hardness-implies-goldbach-and-hl/#构建与核验--build-and-verification)。根目录静态验收：

```bash
python3 ../scripts/check_standard.py
```

## 提交与贡献 / Contributions and milestones

- `2026-12-13 (UTC+8)` · `OurGoldbachProofs` 将 `11` 归入 `conditional-reductions/`，保留原编号与完整 git 历史，使仓库根目录保持纯 S / S- 级旗舰定理。

## 论文、引用与许可证 / Paper, citation, and license

无单独预印本，引用时请注明组织、目录、提交哈希与定理名。统一采用 [Apache-2.0](../LICENSE) 许可证。
