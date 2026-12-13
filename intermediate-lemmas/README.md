# 归档中间引理 / Intermediate Lemmas

[返回总览 / README.md](../README.md) · [LICENSE](../LICENSE)

## 主要结果 / Main results

三项结果均为局部结构引理，量级自评为 Tier C / B-，4.5–5.5 / 10。各目录列出完整假设。

These three structural results range from Tier C to B- (4.5–5.5 / 10). Each folder gives the full hypotheses.

| 目录 / Folder | 核心结论 / Core result | Lean 4.36.0 · `VerifyAll.lean` | 自评 / Tier and score |
| --- | --- | --- | --- |
| [08-walsh-dirichlet-two-unitary-dichotomy](08-walsh-dirichlet-two-unitary-dichotomy/) | 对 $`k\ge7`$ 的 Walsh–Dirichlet 顶层，第一重排的 Gram 矩阵随奇偶变化，第二重排秩亏。 / For the Walsh–Dirichlet top shell, $`V_1^*V_1`$ is $`I`$ for odd $`k`$ and $`2I`$ for even $`k`$, with $`\operatorname{rank}V_2=2^{\lceil(k-3)/2\rceil}`$. | [60 个声明 / declarations](08-walsh-dirichlet-two-unitary-dichotomy/lean/VerifyAll.lean) | C · 4.5 / 10 |
| [09-char3-resultant-collapse-and-cartier-vanishing](09-char3-resultant-collapse-and-cartier-vanishing/) | 特征 3 结式降维。固定次数时 $`r<(p-1)M`$ 保证消失，实际次数版有反例。 / Characteristic-three resultant reduction, fixed-degree vanishing in the stated range and a counterexample to general actual-degree Cartier vanishing. | [55（41 条定理 + 14 个定义或缩写 / 41 theorems + 14 definitions or abbreviations）](09-char3-resultant-collapse-and-cartier-vanishing/lean/VerifyAll.lean) | B- · 5.0 / 10 |
| [10-char3-top-reciprocity-and-kloosterman-collapse](10-char3-top-reciprocity-and-kloosterman-collapse/) | 特征 3 顶次 $`r=3M-2`$ 的符号与加性互反，奇有限域上的 Bessel–Kloosterman 恒等式。 / Sign and additive reciprocity at the top degree in characteristic three, and a Bessel–Kloosterman identity over odd finite fields. | [71（52 条定理 + 19 个其他声明 / 52 theorems + 19 other declarations）](10-char3-top-reciprocity-and-kloosterman-collapse/lean/VerifyAll.lean) | B- · 5.5 / 10 |

## 研究背景与证明方法 / Context and proof method

08 用字符正交性求秩。09 用 Frobenius 映射化简结式。10 用余式计算留数并化简有限和。

08 uses character orthogonality to compute rank. 09 applies Frobenius to resultants. 10 computes residues via remainders to simplify finite sums.

## 构建与核验 / Build and verification

表中链接指向各自的审计文件，共 186 个 `#print axioms` 目标。编译记录和复现命令见各目录。仓库根目录的下列命令只做静态检查。

The linked audits cover 186 declarations. Each folder records the Lean build and reproduction commands. The following check from the repository root is static.

```bash
python3 scripts/check_standard.py
```

## 提交与贡献 / Contributions and milestones

2026-12-13 (UTC+8) · OurGoldbachProofs 将 08–10 归入本目录，保留原编号。 / OurGoldbachProofs archived 08–10 here under their original numbers.

## 论文、引用与许可证 / Paper, citation, and license

无单独论文。引用时请注明组织、目录、提交和定理名。 / No separate papers. Cite OurGoldbachProofs, folder, commit and theorem name. [Apache-2.0](../LICENSE)
