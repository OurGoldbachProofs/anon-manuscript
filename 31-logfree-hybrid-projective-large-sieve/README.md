# 有理数无对数混合射影大筛法 / A Log-Free Hybrid Large Sieve for Rational Numbers

**OurGoldbachProofs · 2027 年 1 月 / January 2027 · 完整预印本与确定性核验（P；Lean 4.36.0 核心形式化与社区拆题进行中） / Full Preprint & Deterministic Verification (P; Lean 4.36.0 Core Formalization & Community Task Split In Progress)**

[英文论文 / PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex) · [英文说明 / Manuscript Notes](MANUSCRIPT.md) · [核验脚本 / Verifier](scripts/verify.py) · [核验日志 / Log](scripts/verify.log)

> **范围与文献归属 / Scope and Literature Attribution**: 本文无条件消去 Matthew Young 定理 1.1（[`arXiv:2208.03358v2`](https://arxiv.org/pdf/2208.03358v2#page=2)）中的 $`(QKTN)^\varepsilon`$ 损失并改进因子 $`K \to \varphi(K)`$，证明 $`2\pi`$ 常数下界与 $`T = Q^{-2}`$ 爆破反例，并建立有理频率高阶 $`2k`$ 次矩上界。短区间非置换计数部分明确引用并致谢 Bloom–Kuperberg、Nouar、Keraitis、Pouly、de la Bretèche 与 Lee–Leong 的相关工作。全文尚未经过独立同行评议，Lean 4.36.0 核心流程形式化正在同步推进。

## 主要结果 / Main results

对任意正整数 $`K, Q, N \ge 1`$、实数 $`T \ge 1`$ 以及任意长度不超过 $`2T`$ 的区间 $`I`$，考虑在变模 $`q \sim Q`$ 上取本原 Dirichlet 特征、在固定模 $`K`$ 上取全体特征、输入为满足 $`N/2 < mn \le N`$ 且 $`(m, n) = 1`$ 的有序对的平方算子范数 $`\Delta_I`$：

```math
\Delta_I \ll \varphi(K)\!\left(Q^2 T + \frac{N}{K}\right),
```

其中隐含常数为**绝对常数**（无任何 $`(QKTN)^\varepsilon`$ 或对数损失，且将 Young 定理 1.1 中的 $`K`$ 改进为 $`\varphi(K)`$）。

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置 / Proof |
| --- | --- | --- |
| **Theorem 1** · 无对数射影有理大筛法 | 对 $`A \le a < 2A`$ 的互异既约分数 $`t/a`$ 上任意复系数，射影型控制加性与本原特征型，单位能量界为 $`O(R + A^2/(Rb))`$（任意 $`b > 0`$），由连续/二进减权核正性与相对导数控制证得 / Projective rational large sieve dominating additive & primitive character forms with unit-energy bound $`O(R + A^2/(Rb))`$ for every $`b > 0`$ | [PDF §§2–4](paper/main.pdf) |
| **Theorem 2** · Young 定理 1.1 无对数改进 | 经模 $`K`$ 特征正交、$`\log(m/n)`$ 窗局部化与保非单位零点平移 $`m \mapsto (m - cn)/K`$，无条件证得 $`\Delta_I \ll \varphi(K)(Q^2 T + N/K)`$，消去 $`(QKTN)^\varepsilon`$ / Unconditional log-free bound $`\Delta_I \ll \varphi(K)(Q^2 T + N/K)`$ removing $`(QKTN)^\varepsilon`$ and improving $`K \to \varphi(K)`$ | [PDF §5](paper/main.pdf) |
| **Theorem 3** · 极值常数 $`2\pi`$ 与 $`T < 1`$ 爆破 | 置 $`I = [T/2, T]`$、$`L = N/K`$、$`\mathcal{R} = \Delta_I / (\varphi(K)(Q^2 T + L))`$：在 $`Q = 1`$ 时随 $`L, T \to \infty`$ 分别趋于 $`2\pi`$（$`T = o(L)`$）与 $`1/2`$（$`L = o(T)`$），故最佳普适常数下界为 $`2\pi`$；在素数 $`Q`$ 与 $`T = Q^{-2} < 1`$ 处比值无界 / Sharp universal constant lower bound $`\ge 2\pi`$ and unbounded blowup at prime $`Q`$ with $`T = Q^{-2} < 1`$ | [PDF §6](paper/main.pdf) |
| **Theorem 4** · 有理频率高阶 $`2k`$ 次矩与锐利尺度 | 对 $`k \ge 2`$、$`P = AT`$、$`E_0 = AT^{2k-1}`$、$`\mathcal{L} = \log(3A)`$、$`B = 2^{2k}-1-4k`$、$`B' = (k-1)^2`$，证得无对数主项界并在 $`T = A`$ 处以单位系数构出至少 $`\mathcal{L}^B`$ 倍超出的锐利下界 / Higher $`2k`$-moment bound with explicit logarithmic exponents $`B, B'`$ and sharp coincidence lower bound at $`T = A`$ | [PDF §§7–8](paper/main.pdf) |

## 研究背景与证明方法 / Context and proof method

Matthew Young（`arXiv:2208.03358v2`, Theorem 1.1）在分析三次矩与混合大筛法时给出了带有 $`(QKTN)^\varepsilon`$ 损失及模因子 $`K`$ 的上界。本文先在射影坐标 $`t/a`$ 上建立一个控制加性与本原特征型的正定二次型（Theorem 1）：经反演后核密度保持正性且对角项绝对可和，并利用相对导数估计用整个正定型的范数控制双分母坐标扰动，从而完全避免引入对数或 $`\varepsilon`$ 因子。

在向 Young 算子范数过渡时（Theorem 2），先在固定模 $`K`$ 上施用特征正交，再沿 $`\log(m/n)`$ 局部化并把射影比较置于平移 $`m \mapsto (m - cn)/K`$ 之前，从而保留非单位元上的零点；对窗中心积分使每个存活输入带精确权重 $`1/T`$，直接得到 $`\varphi(K)(Q^2 T + N/K)`$。Theorem 3 通过居中 Gram 矩阵的导体反演公式与素模递推给出 $`2\pi`$ 下界与 $`T = Q^{-2}`$ 爆破，Theorem 4 通过直接计数与模估计给出高阶 $`2k`$ 矩上界及临界高度 $`T = A`$ 处的反例。

## 构建与核验 / Build and verification

本目录包含完整 LaTeX 源码、编译后 PDF 与零外部依赖 Python 标准库精确有理/整数核验脚本（覆盖 `3,584` 个核密度点、`450,912` 组 Fourier 充分不等式、`Q = 13, K = 210, N = 35490` 上 `13,896` 输入的精确 Gram 特征值包络，以及 Theorem 3/4 有限证书）：

```bash
# 编译论文 PDF
(cd paper && for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)

# 运行完整确定性有理/整数核验脚本（零第三方依赖）
python3 -I -B -W error scripts/verify.py --dry
python3 -I -B -W error scripts/verify.py --full
```

- `scripts/verify.log` 精确 SHA-256：`d0c9ee305608f693fc5e3fa0b046677a4c4d99d64949c382ca4e33f7f080d02d`（`174` 行全量输出，末行 `PASS`）。

## 提交与贡献 / Contributions and milestones

| 日期 / Date | 里程碑 / Milestone | 说明 / Details |
| --- | --- | --- |
| `2027-01-02` | 初版手稿与确定性核验入仓占位 / Initial preprint & exact verification bundle | 首次提交完整预印本 [paper/main.pdf](paper/main.pdf)（Theorems 1–4）、[MANUSCRIPT.md](MANUSCRIPT.md) 与确定性脚本 [scripts/verify.py](scripts/verify.py) / [scripts/verify.log](scripts/verify.log)（`PASS`，SHA-256 `d0c9ee305608...`）；Lean 4.36.0 核心形式化与 `eh-moment-frontier` 社区拆题正在同步推进。 |

## 论文、引用与许可证 / Paper, citation, and license

- 作者署名：`OurGoldbachProofs`（`\author{OurGoldbachProofs}`）。
- 许可证：本目录与主仓一致采用 **Apache-2.0** 许可证，详见上级目录 [`LICENSE`](../LICENSE)。
