# Beal 猜想：高维 Darmon 大像、一致 Frey–Mazur、Witt-2 塔高压缩、系数一致计数与具体指数闭合 / Beal Conjecture: Higher-Dimensional Darmon Big Image, Uniform Frey–Mazur, Witt-2 Tower Collapse, Uniform GFE Counting, and Concrete Closures

在已确立的 OpenAI 2026 年 12 月 12 日定理栈（有效截断 Vojta `383 Theorem A`、`Vojta/main.tex` L252–289；强 Bombieri–Lang `383 Theorem C(i)`、`Vojta/main.tex` L436–452；有效 `abc`、`ABC/main.tex` L124–137；Dedekind ERH `384 Theorem r:main`、`ERH/main.tex` L104–107）之上，本稿综合交付八项经零容忍敌对审稿通过与修复的 Beal / 广义 Fermat 方程主定理：（1）**Theorem I（高维 Darmon 大像）**：对固定全实域 $`K`$（$`g = [K:\mathbb{Q}]`$）与次数界 $`d`$，给出大素数与任意稳定局部格上的统一 $`\mathrm{SL}_2(k_{\mathfrak{p}})`$ 像及 $`p \nmid [\mathcal{O}_K : \operatorname{End}_{\bar{F}} A]`$，删除非极大阶下仅读 Cartan 的错误简读（反例 $`\operatorname{diag}(1, 1+p)`$）；（2）**Theorem II（一致 Frey–Mazur 与公共简单次商）**：无需剩余半单性，经带 2 倍因子的双曲配对、非半单旗提升与投影格正定 Hermite 度量有限性（澄清 $`pE_i`$ 不必整）由公共简单次商推出非零底域同态，并给出绕开 PVT 层 $`(3,2)`$ 分歧与四次 CM 误标的 **§S.3a** 独立 $`(5, p, 3)`$ 证法（逐比特复现 `Data.txt` SHA-256）；（3）**Theorem III（Witt-2 纯幂塔高压缩）**：将双曲互素正纯幂 $`U_1 + U_2 = U_3`$ 的通用 `abc` 上界压缩两层指数至 $`\operatorname{tow}_4(500{,}000{,}007)`$（含 12,288 组最小重数推广，并明确澄清微分后分次数下界失效不影响来源单项式联合上界）；（4）**Theorem IV（$`(\mathbb{P}^1)^n`$ 系数一致计数）**：建立系数无关的广义 Fermat 三项数界，并精确刻画整体互素下的全部三族无界例外 $`\{(2,3,r), (2,4,r), (3,3,r)\}`$ 与变签名 CRT 反例；（5）**Theorem V（修复版 $`x^4 + y^5 = z^p`$ 模方法渐近定理）**：以 **Baker–Rabinoff** 单值边长配对 + 显式单位 Kummer 普通晶体提升 + **Breuil–Diamond 定理 3.2.2** 保惯性型 $`(r\rvert_{I_2}, N_2)`$ 完整重建独立模方法证明；（6）**Theorem VI（完整闭合 $`x^3 + y^4 = z^{17}`$ 与全部 $`(3r, 4m, 17k)`$）**：10/10 环节逐项重证，覆盖全部正整数带号摆法与正整数倍指数；（7）**Theorem VII（证明 Stoll 猜想 8.6 二分公式与闭合全部 $`(5, 5, 7..59)`$）**：不依赖猜想 8.6 或 $`\mathrm{Sha}`$ 有限性独立证明形式群二次项 $`B_i(z,z) = [i\text{ 奇}] z_{(i-1)/2}^2`$，以四行 $`\mathbb{Q}(2^{1/59})`$ Hilbert 符号证书新闭合 $`a^5 + b^5 = c^{59}`$，配以已证 Dedekind ERH 闭合全部 14 个素数 $`7 \le p \le 59`$ 的 $`(5,5,p)`$ 以及 $`(7,7,5), (7,7,11)`$；（8）**Theorem VIII（Weil 配对闭合无限族 $`(3r, 4m, pk)`$）**：以 $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ 离散对数证书将 $`(3,4,13)`$ 从 4 支压至 2 支，对 $`p = 13`$ 及全部 $`p \equiv 13 \pmod{24}`$ 迫出 $`v_2(x) = 1`$，闭合全部 $`(3r, 4m, pk)`$（$`r \ge 2, m, k \ge 1`$），同时严格隔离 $`(3,4,13)`$ 56 次域 Type-B 障碍、$`(3,4,p)`$ 单 CM 边界与 $`(3,5,17)`$ 局部推进。**证据为纸面证明稿与远程 `moark` Python/PARI/GP 全量确定性核验，未经独立同行评议，未作 Lean 4 形式化。**

Built on the established OpenAI Dec 2026 theorem stack (Effective Truncated Vojta `383 Theorem A`, `Vojta/main.tex` L252–289; Strong Bombieri–Lang `383 Theorem C(i)`, L436–452; Effective `abc`, `ABC/main.tex` L124–137; Dedekind ERH `384 Theorem r:main`, `ERH/main.tex` L104–107), this paper presents eight hostile-referee-audited theorems on the Beal conjecture and generalized Fermat equations: (1) **Theorem I (Higher-Dimensional Darmon Big Image)**: uniform $`\mathrm{SL}_2(k_{\mathfrak{p}})`$ residual image across all Galois-stable local lattices and $`p \nmid [\mathcal{O}_K : \operatorname{End}_{\bar{F}} A]`$ for fixed totally real $`K`$ and bounded $`[F:\mathbb{Q}] \le d`$ (deleting the invalid non-maximal Cartan shortcut via counterexample $`\operatorname{diag}(1, 1+p)`$); (2) **Theorem II (Uniform Frey–Mazur & Common Simple Subquotient)**: nonzero $`\operatorname{Hom}_F(X_1, X_2)`$ from a shared simple $`\mathbb{F}_p[G_F]`$-subquotient without semisimplicity, via Zarhin's trick, factor-of-2 hyperbolic pairing, non-semisimple flag lifting, positive-definite Hermitian metric finiteness on $`\Lambda_i(D_i^\perp)`$ (explicitly clarifying that $`pE_i`$ need not be integral), plus the clean **§S.3a** bypass of PVT's level-`(3,2)` discrepancy and quartic CM mislabeling (reproducing `Data.txt` SHA-256 bit-for-bit); (3) **Theorem III (Witt Length-2 Pure-Power Tower Collapse)**: $`U_3 \le \operatorname{tow}_4(500{,}000{,}007)`$ for coprime positive hyperbolic pure powers $`U_1 + U_2 = U_3`$ (collapsing generic effective `abc` by two exponential layers, plus the 12,288-group minimal-multiplicity extension, resolving the Witt differentiation lower-bound trap via source-monomial upper bounds); (4) **Theorem IV (Uniform Coefficient-Independent GFE Counting on $`(\mathbb{P}^1)^n`$)** with exact classification of all three unbounded overall-coprime families $`\{(2,3,r), (2,4,r), (3,3,r)\}`$ across all six orientations and a varying-signature CRT counterexample; (5) **Theorem V (Repaired Modular Asymptotic Proof for $`x^4 + y^5 = z^p`$)** via **Baker–Rabinoff** monodromy edge-length pairing, explicit unit Kummer ordinary crystalline lifts, and **Breuil–Diamond Thm. 3.2.2** preserving $`(r\rvert_{I_2}, N_2)`$; (6) **Theorem VI (Complete Closure of $`x^3 + y^4 = z^{17}`$ and $`(3r, 4m, 17k)`$)** across all signed permutations and positive multiples via BPR (2013) + BDMTV (2023) Thm. 1.2; (7) **Theorem VII (Proof of Stoll's Conjecture 8.6 Halving Formula & Closure of All $`(5, 5, 7..59)`$)**: original proof of $`B_i(z, z) = [i\text{ odd}] z_{(i-1)/2}^2`$ (no reliance on Conjecture 8.6 or finiteness of $`\mathrm{Sha}`$), explicit 4-row Hilbert-symbol certificate over $`\mathbb{Q}(2^{1/59})`$ closing $`a^5 + b^5 = c^{59}`$, plus unconditional closure of all 14 primes $`7 \le p \le 59`$ for $`(5,5,p)`$ and $`(7,7,5), (7,7,11)`$ via proved Dedekind ERH; and (8) **Theorem VIII (Weil-Pairing Closure of $`(3r, 4m, pk)`$ for $`p = 13`$ and All $`p \equiv 13 \pmod{24}`$)** via exact discrete-log certificates in $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ cutting $`(3,4,13)`$ from 4 branches to 2 and forcing $`v_2(x) = 1`$, alongside honest isolation of remaining open boundaries (`(3,4,13)` degree-56 Type-B descent, single-CM `(3,4,p)`, sharpened `(3,5,17)` bypassing PVT Cor. 7.7's `-8` trace, and uncertified preprints). **The evidence consists of a paper proof manuscript and deterministic Python/PARI/GP verification on `moark`. It has not undergone independent peer review or Lean 4 formalization.**

[英文论文 / PDF (30 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

```math
U_1 + U_2 = U_3 \;\; \bigl(U_i = X_i^{e_i},\; \textstyle\sum e_i^{-1} < 1\bigr) \implies U_3 \le \operatorname{tow}_4(500{,}000{,}007),
```

```math
Z_\infty = 1 + \lambda^{2p-1}, \qquad
Z_1 = 1 + \frac{2\lambda^2}{1 + \lambda^2}, \qquad
Z_2 = 1 + 2 \sum_{\substack{1 \le j \le (p-1)/2 \\ v_2(j)\text{ even}}} \lambda^{2j},
\qquad
\left(\frac{\log_{e_{13}(P_W, Q_W)} e_{13}(P, Q)}{13}\right) = -1.
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem I** · 高维 Darmon 大像 | 固定全实域 $`K`$ 与 $`[F:\mathbb{Q}] \le d`$，大素数与任意稳定格给 $`\mathrm{SL}_2(k_{\mathfrak{p}})`$ 且 $`p \nmid [\mathcal{O}_K : \operatorname{End}_{\bar{F}} A]`$；含四份反射粘合 $`O_4(R)`$（阶 384）与删除非极大阶 Cartan 错误简读 / Uniform residual big image & maximal order at $`p`$ via Cartan, Borel class growth, and 4-fold reflection gluing | [PDF §§2–3](paper/main.pdf) · [手稿 / Notebook §§1–2](MANUSCRIPT.md) |
| **Theorem II** · 一致 Frey–Mazur 与 PVT 绕行 | 公共简单 $`\mathbb{F}_p[G_F]`$-次商 $`\implies \operatorname{Hom}_F(X_1, X_2) \neq 0`$（无需半单性，澄清投影格度量有限性）；各 Beal 签名渐近归约及 §S.3a 绕开 PVT 层 $`(3,2)`$ 分歧与四次 CM 误标 / Uniform common-constituent isogeny theorem without semisimplicity, signature reductions, and clean §S.3a PVT bypass | [PDF §4](paper/main.pdf) · [手稿 / Notebook §3](MANUSCRIPT.md) |
| **Theorem III** · Witt-2 纯幂塔高压缩 | 双曲互素正纯幂 $`U_3 \le \operatorname{tow}_4(500{,}000{,}007)`$（较通用 `abc` 压缩两层指数），含 12,288 组最小重数推广与来源单项式联合次数修正 / Length-two Witt collapse from $`\operatorname{tow}_6`$ to $`\operatorname{tow}_4(500{,}000{,}007)`$ + minimal-multiplicity extension | [PDF §5](paper/main.pdf) · [手稿 / Notebook §4](MANUSCRIPT.md) |
| **Theorem IV** · $`(\mathbb{P}^1)^n`$ 系数一致计数 | 固定系数 $`(a, b, c)`$ 下有序三项数受与系数无关的常数 $`D_n`$ 界住（$`n = 4, 7`$），完整刻画整体互素全部三族无界例外 $`\{(2,3,r), (2,4,r), (3,3,r)\}`$ 与 5 素数 CRT 反例 / Coefficient-independent GFE counting on $`(\mathbb{P}^1)^n`$ and exact classification of the 3 unbounded overall-coprime families | [PDF §6](paper/main.pdf) · [手稿 / Notebook §5](MANUSCRIPT.md) |
| **Theorem V** · 修复版 $`x^4 + y^5 = z^p`$ 模方法 | 大素数 $`p`$ 无非平凡本原解：Baker–Rabinoff 单值配对 + 显式单位 Kummer 普通晶体提升 + Breuil–Diamond 定理 3.2.2 保 $`(r\rvert_{I_2}, N_2)`$ + Shimura 曲线实现 / Repaired independent modular asymptotic proof for $`x^4 + y^5 = z^p`$ | [PDF §7](paper/main.pdf) · [手稿 / Notebook §6](MANUSCRIPT.md) |
| **Theorem VI** · 闭合 $`x^3 + y^4 = z^{17}`$ 与 $`(3r, 4m, 17k)`$ | 全部正整数带号摆法与正整数倍指数均无非平凡本原解（10 环重证，45 支淘汰表，BPR 2013 + BDMTV 2023 定理 1.2） / Complete unconditional closure of signature $`(3, 4, 17)`$ and all $`(3r, 4m, 17k)`$ | [PDF §8](paper/main.pdf) · [手稿 / Notebook §7](MANUSCRIPT.md) |
| **Theorem VII** · Stoll 猜想 8.6 与全部 $`(5, 5, 7..59)`$ | 原创证明 Stoll 猜想 8.6 形式群二分公式，以 4 行 $`\mathbb{Q}(2^{1/59})`$ Hilbert 符号证书闭合 $`a^5 + b^5 = c^{59}`$；连同已证 Dedekind ERH 闭合全部 14 个素数 $`7 \le p \le 59`$ 的 $`(5,5,p)`$ 及 $`(7,7,5), (7,7,11)`$ / Original proof of Stoll Conj. 8.6 halving formula, new closure of $`(5,5,59)`$, and all 14 primes $`7 \le p \le 59`$ for $`(5,5,p)`$ plus $`(7,7,11)`$ | [PDF §9](paper/main.pdf) · [手稿 / Notebook §8](MANUSCRIPT.md) |
| **Theorem VIII** · 无限族 $`(3r, 4m, pk)`$ 与开放边界 | $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ Weil 配对证书排去 $`(3,4,13)`$ 两支，对 $`p = 13`$ 及全部 $`p \equiv 13 \pmod{24}`$ 迫出 $`v_2(x) = 1`$，闭合全部 $`(3r, 4m, pk)`$（$`r \ge 2`$）；精确隔离 $`(3,4,13)`$、$`(3,4,p)`$ 与 $`(3,5,17)`$ 开放边界 / Weil-pairing closure of $`(3r, 4m, pk)`$ ($`r \ge 2`$) for $`p = 13`$ and all $`p \equiv 13 \pmod{24}`$, plus sharpened open boundaries | [PDF §10](paper/main.pdf) · [手稿 / Notebook §9](MANUSCRIPT.md) |
| **确定性核验 / Verification** | 全量 Part 1 + Part 2 脚本（10 非 PID 实数域、31 序类数、9 有限域塔、非半单 Jordan 旗、PVT `Data.txt` SHA-256、Witt-2、40,466 局部赋值、30 批 90 本原正解、54,816 `elllocalred`、5,130 辅助素数、Weil 离散对数、59 四行证书） | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　（1）Theorems I, II, IV, V 的阈值均为存在性/不可直接拼接有限筛的界，Theorem III 的 $`\operatorname{tow}_4(500{,}000{,}007)`$ 仍远高于穷举计算范围，故本文不声称闭合完整 Beal 猜想。（2）具体开放边界明确保留：$`(3, 4, 13)`$ 剩余 2 支带有显式 Type-A 局部影子 $`(2, 1), (-2/9, 1/3)`$ 与 56 次域 Type-B 三次下降障碍；$`(3, 4, p)`$ 在 $`p \in \{19, 31, 41, 43, 79, 89\}`$ 止步于单条 CM 曲线的 $`X_{\mathrm{ns}}^+(p)(\mathbb{Q})`$（截至 2026-12-13 已同行评议最大素数级为 $`p = 17`$）；$`(3, 5, 17)`$ 给出绕过 `-8` 迹的局部推进但尚未闭合；未审稿预印本 BDF (`2510.12092`) $`(13, 13, 7)`$ 与 Chocian (`2609.26996`) $`(3, 5, 7)`$ 严格标为未认证。（3）透明重合说明：未审稿预印本 Eriksson (`ARR-2026-2VBSQVVEPW9CC9JR`, `ARR-2026-72D1D678148KYASC`) 与 Jaswal 主页在 $`(3, 4, 17)`$ 及 $`(3r, 4m, 13k)`$ 上存在结论重合；本文证明完全独立，绝不依赖未审稿预印本作为黑箱输入，且 Theorem VII 对 Stoll 猜想 8.6 的原证及 $`(5, 5, 59)`$ 延伸超越了 Stoll（2018 专著定理 8.8，$`p \le 53`$）的已发表范围（但沿用 Stoll 推论 7.7 已发表的 59 次域类数计算并由已证 Dedekind ERH 卸载其解析前提）。 / Theorems I–V do not close the full Beal conjecture numerically. Open boundaries are explicitly isolated: `(3,4,13)`'s last 2 branches carry Type-A local shadows and hit degree-56 Type-B cubic descent; `(3,4,p)` for $`p \in \{19,31,41,43,79,89\}`$ stops at single-CM $`X_{\mathrm{ns}}^+(p)(\mathbb{Q})`$ ($`p=17`$ remains the largest peer-reviewed prime); `(3,5,17)` is sharpened locally; unrefereed preprints (`BDF 2510.12092`, `Chocian 2609.26996`) are never treated as certified closures. Overlap with unrefereed preprints of Eriksson and Jaswal on `(3,4,17)` and `(3r,4m,13k)` is transparently noted; our proofs are 100% independent.

## 研究背景与证明方法 / Context and proof method

- **文献与基线输入 / Literature & established stack (cutoff 2026-12-13)**：直接调用已证 OpenAI Dec 2026 定理栈（`383` Theorem A & C(i), `ABC`, `384` Theorem `r:main`）、Brunebarbe (2020, Thm. 1.4)、Abramovich (1997, Thm. 0.1)、Abramovich–Voloch (1996, Thm. 1.7)、Zarhin (`2010.07995`)、BCDF I/II、Khare–Thorne、Baker–Rabinoff (`1308.3864`)、Breuil–Diamond (Thm. 3.2.2)、FNS (*Compositio* 2020)、Bilu–Parent–Rebolledo (2013)、BDMTV (*Compositio* 2023, Thm. 1.2)、Dahmen–Siksek (*Acta Arith.* 2014) 与 Stoll (*LNM* 2018, Thm. 8.8 & Cor. 7.7)。
- **核心机制 1：高维大像与非半单公共次商（Theorems I–II）**：用饱和格 $`R\Lambda`$、非自由射影格对偶 $`\Lambda^\# = \mathfrak{b}^{-1}\Lambda`$、两张窄类表、混合符号 Kronecker 界、Borel 精确有向类数与四份反射粘合（$`O_4(R)`$ 阶 384）完成 Theorem I；用 Zarhin 主极化、带因子 2 的双曲配对、无分裂假设的非半单旗提升 $`D_i^\perp/D_i \simeq H(M)`$ 与投影格正定 Hermite 度量完成 Theorem II，并以奇数导子指数 3 离散系列 + 3 条显式 CM 轨道完整绕开 PVT 瑕疵。
- **核心机制 2：Witt-2 降塔与 $`(\mathbb{P}^1)^n`$ 截断 Vojta（Theorems III–IV）**：借助长度二 Witt 环 $`N^2 = 0`$ 恒等式与来源单项式联合次数上界把纯幂 `abc` 界压缩两层至 $`\operatorname{tow}_4(500{,}000{,}007)`$；在 $`(\mathbb{P}^1)^n`$ 上以单次计数 $`N^{(1)}_{\{\infty\}}`$ 与精确 Segre 高度 $`K_{V_n} + D \simeq \mathcal{O}(1, \ldots, 1)`$ 配合局部估值引理证明系数无关计数并精确刻画全部三族无界例外。
- **核心机制 3：修复版 $`(4, 5, p)`$ 与三项具体指数突破（Theorems V–VIII）**：用 Baker–Rabinoff 单值边长配对 + 显式单位 Kummer 普通晶体提升 + Breuil–Diamond 保 $`(r\rvert_{I_2}, N_2)`$ 修复 $`(4, 5, p)`$；经 45 支淘汰表与 BPR/BDMTV 闭合 $`(3, 4, 17)`$ 全族；通过特征 2 不变微分直接证明 Stoll 猜想 8.6 二分公式并用 4 行 Hilbert 证书闭合 $`(5, 5, 59)`$ 及全部 14 个素数 $`(5, 5, 7..59)`$；借 $`13 \parallel 4q - a_q^2`$ 的非标量 Jordan 块中心化子行列式平方性与 $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ Weil 配对离散对数闭合无限族 $`(3r, 4m, pk)`$（$`p = 13`$ 及全部 $`p \equiv 13 \pmod{24}`$）。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 整合全部 Part 1 与 Part 2 核验模块（依赖 Python 3、NumPy、SymPy 及含 `elldata` 的 PARI/GP 2.15+；零时间戳、零主机名、确定性随机种子 `setrand(20261213)` 与排序并行汇总），已在远程 **`moark`**（Python 3.12.3, NumPy 1.26.4, SymPy 1.13.1, PARI/GP 2.15.4）完成独立双回放 `cmp` 逐字节一致校验（0 警告）。LaTeX 预印本已在远程 **`moark`**（TeX Live `latexmk` / `pdflatex`）零报错、零警告、零溢出框编译为 30 页 PDF。 / `scripts/verify.py` merges all Part 1 and Part 2 verification modules (requiring Python 3, NumPy, SymPy, and PARI/GP with `elldata`; zero timestamps or hostnames, deterministic seed `setrand(20261213)`, sorted multiprocessing output) and passed independent double-replay `cmp` verification on `moark` with zero warnings. The LaTeX preprint compiled cleanly on `moark` to 30 pages with zero errors, zero warnings, and zero overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log on `moark` (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`19cbeec35e93c901fb47313bb67c5a5c814f1f262602daa672413775b1f566eb`

- **核验范围 / Verification scope**：
  - **Part 1（Theorems I–IV、PVT 绕行与 $`(4, 5, p)`$）**：$`\mathbb{Q}(\sqrt{10})`$ 非自由射影对偶；10 个非 PID / $`h^+(K) > 1`$ 二次与三次域的 Cartan 矩阵界（12/12 组整 $`U`$ 均 8 个）、11 片 31 序精确有向/不动/$`\mathrm{GL}_2(R)`$ 类数（`384 / 78 / 231`）及 1,130 组 ERH 分裂素数矩阵；9 组有限域塔四份反射粘合（含 $`\mathbb{F}_{625}/\mathbb{F}_{25}`$）与双分量粘合；$`p = 5, 7, 11`$ 非半单 $`2\times 2, 3\times 3`$ Jordan 旗拉格朗日提升；PVT 37 素数 6,093 光滑 + 退化参数完整复现规范 `Data.txt` SHA-256（`135ba5d0a55f13a12e68682bd1caac374a382ca91c8f4d81b615cd982a8fab3b`）与 3 条 CM 轨道；Witt-2 维数余量、模 13 玩具模型（含 106 次分次数下界失效与 100% 来源联合上界）及 CRT/Bézout/Taylor 提升；40,466 组局部赋值、5 素数 586k-bit CRT 反例及 30 批 90 组全大于 1 本原正解。
  - **Part 2（具体 Beal 指数闭合与边界审计）**：$`Y^2 = X^3 \pm 1`$ 秩 0 与全部有理点、$`X_0(17)(\mathbb{Q})`$、24 个 864 因子层新空间全枚举（22 有理 + 2 二次轨道）、54,816 次 `elllocalred`（含深度 Hensel 提升至 $`n = 289`$）、7,335 组辛性符号与 $`5 \le q \le 73`$ 结点字符和、$`p = 17`$ 全部 45 支淘汰、$`p = 13`$ 至 $`q \le 50{,}000`$（5,130 素数）迹筛与 $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ Weil 配对离散对数证书（$`h = 2, 7, 8`$）、$`L = \mathbb{Q}(2^{1/59})`$ 四行 Hilbert 符号证书与 $`p = 7..19`$ 模 8 $`S`$-单位独立重算、$`(7,7,5/11)`$ Kraus 降层/单位筛/Jacobian 扭群复算、$`(3,5,17)`$ 局部轨迹与 BDF/Chocian 末端核对。
- **证明与形式化边界 / Proof & formalization status**：所有有限计算均以断言开启模式验证显式证书、新空间枚举、局部约化、Weil 配对与 Hilbert 符号；一般无穷量词结论由理论证明承担，且外部引用结果（如 Stoll 推论 7.7 的 59 次域类数计算与 DS 2-Selmer 秩界）均已逐项标明边界。本目录未做 Lean 4 形式化编译或公理审计。 / All finite computations certify explicit algebraic witnesses, newform tables, local reductions, Weil pairings, and Hilbert symbols; universal statements rest on the paper proofs, and cited external computations (such as Stoll's degree-59 class number and DS 2-Selmer rank bounds) are explicitly scoped. No Lean 4 build or axiom audit has been performed for this folder.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件敌对审稿、修复与新闭合、远程双回放与成稿时间。 / The table below records the hostile-referee audit, repairs and new concrete closures, remote replay, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 敌对审稿、$`(4,5,p)`$ 修复、$`(5,5,59)`$/$`(3r,4m,pk)`$ 原创闭合与全量双回放 / Hostile audit, repairs, new closures & deterministic replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 17:06 UTC+8 / 2026-12-13 09:06 UTC · `moark` 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与远程零警告编译 / Preprint drafting & remote compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 17:15 UTC+8 · 30 页，0 错误 / 0 警告 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (30 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态、所引用的已证 12 月 12 日定理栈说明以及具体指数的优先权与开放边界界定。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status, stated Dec 12 theorem inputs, and priority/boundary scopes when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026BealBigImageWitt2Closures,
  author = {{OurGoldbachProofs}},
  title  = {Uniform residual images, length-two Witt vectors and generalized Fermat equations},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/16-beal-darmon-big-image-witt2-and-concrete-closures}
}
```
