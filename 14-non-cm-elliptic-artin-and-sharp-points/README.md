# 非 CM 椭圆曲线 Artin 猜想：$`r \ge 7`$ 完整幂余项渐近、$`r = 6`$ 最优六维 Cohn–Elkies 判据、显式 13 点与锐利 17 点单点生成定理 / Non-CM Elliptic Artin Conjecture: Full Power-Saving Asymptotic for $`r \ge 7`$, Optimal 6D Cohn–Elkies Criterion for $`r = 6`$, Explicit 13-Point and Sharp 17-Point Generation Theorems

在已确立的 Dedekind 广义黎曼猜想（OpenAI, Dec 2026, `384`, `ERH/main.tex` `cor:short` 一致短区间 Chebotarev 定理）框架下，我们对定义于 $`\mathbb{Q}`$ 上的非 CM 椭圆曲线 $`E`$ 与自由子群 $`\Gamma \subset E(\mathbb{Q})`$ 的约化满射问题建立四组递进结果：（1）**$`r \ge 7`$ 完整幂余项渐近（Theorem A）**：通过构造非正规 Borel 商直线子域 $`F_\ell = K_\ell^N`$（次数 $`(\ell+1)k, k = \ell^r(\ell-1)`$）及其精确一次素理想恒等式 $`\pi_{C_\ell} = \pi_{F_\ell}^{(1)}/k - (\ell/\lvert G_\ell \rvert)\pi_{K_\ell}^{(1)}`$，在无需一般 Artin 全纯性假设（AHC）的前提下把逐模误差压至 $`O(\ell\sqrt{X})`$ 同时保留可求和主项 $`1/((\ell-1)\ell^r)`$，对全部秩 $`r \ge 7`$ 证得完整渐近式 $`\pi_{E, \Gamma}(X) = D_\Gamma \operatorname{Li}(X) + O_{E, \Gamma, \varepsilon}(X^{1 - \kappa_r + \varepsilon})`$（$`\kappa_r = (r-6)/(6r+4)`$，$`\kappa_7 = 1/46`$），超越 Gupta–Murty（1986 秩 $`\ge 18`$；1990 秩 $`\ge 11`$ 完整密度与 $`r \ge 7`$ 真子集下界）；（2）**$`r = 6`$ 精确变分极值与 Cohn–Elkies 强化判据（Theorem B）**：结合 Fontaine 有限平坦群概形判别式界、独立推导的 Weil–Poitou 显式公式（证得 $`A_* = 1/(4\sqrt{3})`$ 为负矩精确最优核常数）与六维高斯 Poisson 求和，证明径向核方法的精确变分下确界由六维 Epstein 能量极小值 $`m_6 = \min_{\operatorname{covol}(M)=1}\sum_{0 \neq v \in M}\lVert v \rVert^{-8}`$ 决定，并通过 15 次伴随 Laguerre 对偶多项式 Sturm 实根证书（$`g = 0.924980049580 > 0.92498`$）与 $`E_6`$ 格壳枚举证得双侧有理证书 $`15.016910 < m_6 < 15.293571`$，将基线门槛 $`C(R)`$ 严格收紧 **$`11.82\%`$** 至 $`C_{\mathrm{cert}} \approx 0.881774\,C(R)`$（并证得核优化本身因 $`m_6 < \infty`$ 无法令 $`C_*`$ 归零）；（3）**双曲线显式 13 点单点生成定理（Theorem C）**：结合六维交格界 $`k_i + k_j \le 8`$、经认证的区间调节子上界（Rubinstein 秩 6 曲线 $`E`$ 上 $`\det Q_E \in (2.483608, 2.491001), C_{\mathrm{cert}}(E) < 0.225`$；秩 7 曲线 $`E'`$ 前六点 $`E'_6`$ 上 $`\det Q_{E'_6} < 12.118007, C_{\mathrm{cert}}(E'_6) < 0.263`$）与全素层饱和证书，在**两条显式曲线 $`E`$ 与 $`E'_6`$** 上取 5 次多项式族 $`P(t) = \sum_{i=1}^6 t^{i-1} T_i`$ 于 **$`t = 6, 12, \ldots, 78`$**，证得 $`d_{13} = 0.2661848 > 0.263 > C_{\mathrm{cert}}`$，推出 13 点并集具有正自然下密度、至少一个固定点具有正自然上密度的原根素数；（4）**任意 17 参数锐利单点定理与 16 点最优壁垒（Theorem D）**：通过 $`s = 7, 5, 3, 2`$ 上的精确有理逆向动态规划 `(B4)`，将 $`E`$ 上任意互异整数参数的门槛从 169 压降近 10 倍至 **任意 17 个互异整数**（$`d_{17} = 0.2287758 > 0.225`$，全整数集至多 16 个零上密度例外），并构造显式 16 点配置 $`t = i + j\prod_{\ell \le 997}\ell`$（$`0 \le i, j \le 3`$，$`d_{13} = 0.2212190 < 0.2215 < C_*`$）证明 **17 是判据 `(B1)+(A1)` 下的精确最小统一门槛**。**证据为纸面证明稿、纯标准库精确有理证书与确定性 C++20 百万素数普查，未经独立同行评议，未作 Lean 4 形式化。**

Using the established Dedekind Extended Riemann Hypothesis (OpenAI, Dec 2026, `384`, `ERH/main.tex` `cor:short` uniform short-interval Chebotarev theorem), we establish four advances on the Elliptic Artin conjecture for non-CM elliptic curves $`E/\mathbb{Q}`$ and free subgroups $`\Gamma \subset E(\mathbb{Q})`$: (1) **Full power-saving asymptotic for rank $`r \ge 7`$ (Theorem A)**: via a non-normal Borel quotient-line subfield $`F_\ell = K_\ell^N`$ of degree $`(\ell+1)\ell^r(\ell-1)`$ and the exact degree-1 prime ideal identity $`\pi_{C_\ell} = \pi_{F_\ell}^{(1)}/k - (\ell/\lvert G_\ell \rvert)\pi_{K_\ell}^{(1)}`$, we obtain per-modulus error $`O(\ell\sqrt{X})`$ with summable main term $`1/((\ell-1)\ell^r)`$ without general Artin Holomorphy (AHC), proving $`\pi_{E, \Gamma}(X) = D_\Gamma \operatorname{Li}(X) + O_{E, \Gamma, \varepsilon}(X^{1 - \kappa_r + \varepsilon})`$ with $`\kappa_r = (r-6)/(6r+4)`$ ($`\kappa_7 = 1/46`$), improving Gupta–Murty (1986, $`r \ge 18`$; 1990, $`r \ge 11`$ full density with AHC and $`r \ge 7`$ strict subset only); (2) **Exact 6D variational optimum & Cohn–Elkies criterion for $`r = 6`$ (Theorem B)**: combining Fontaine's fppf discriminant bound, a self-contained Weil–Poitou explicit formula (proving $`A_* = 1/(4\sqrt{3})`$ is exact optimum for the negative moment), and 6D Gaussian Poisson summation, we prove that the radial-kernel infimum is governed by the 6D Epstein zeta minimum $`m_6 = \min_{\operatorname{covol}(M)=1}\sum_{0 \neq v \in M}\lVert v \rVert^{-8}`$, and certify via a degree-15 associated Laguerre Cohn–Elkies dual polynomial (exact Sturm root counts `= 0`, $`g = 0.924980049580 > 0.92498`$) and $`E_6`$ shell enumeration that $`15.016910 < m_6 < 15.293571`$, sharpening $`C(R)`$ by **$`11.82\%`$** to $`C_{\mathrm{cert}} \approx 0.881774\,C(R)`$ while proving $`C_* > 0`$ blocks kernel-only closure of the critical window `(11.1)`; (3) **Explicit 13-point generation theorem on both curves (Theorem C)**: using the rank-6 intersection bound $`k_i + k_j \le 8`$, certified interval regulators ($`\det Q_E \in (2.483608, 2.491001)`$, $`C_{\mathrm{cert}}(E) < 0.225`$; $`\det Q_{E'_6} < 12.118007`$, $`C_{\mathrm{cert}}(E'_6) < 0.263`$), and full saturation checks, the 13 points $`P(t) = \sum_{i=1}^6 t^{i-1} T_i`$ at **$`t = 6, 12, \ldots, 78`$** satisfy $`d_{13} = 0.2661848 > 0.263 > C_{\mathrm{cert}}`$ on **both** Rubinstein's rank-6 curve $`E`$ and the rank-6 sublattice $`E'_6`$ of Rubinstein's rank-7 curve $`E'`$, so their union has positive natural lower density and at least one fixed point has positive natural upper density of primitive-root primes; and (4) **Sharp arbitrary 17-point theorem & 16-point barrier on $`E`$ (Theorem D)**: exact rational backward DP `(B4)` over $`s = 7, 5, 3, 2`$ cuts the arbitrary-integer threshold on $`E`$ from 169 to **any 17 distinct integers** ($`d_{17} = 0.2287758 > 0.225`$, at most 16 exceptional parameters in $`\mathbb{Z}`$), while the explicit 16-point configuration $`t = i + j\prod_{\ell \le 997}\ell`$ ($`0 \le i, j \le 3`$) gives $`d_{13} = 0.2212190 < 0.2215 < C_*`$, proving **17 is the exact sharp minimum** of criterion `(B1)+(A1)`. **The evidence consists of a paper proof manuscript, exact rational certificates in pure Python stdlib, and a deterministic C++20 prime scan up to $`2 \times 10^6`$. It has not undergone independent peer review or Lean 4 formalization.**

[英文论文 / PDF (24 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 全商群分布 / Full quotient distribution

**定理 E（附录 B）**：对非 CM 的 $E/\mathbb Q$ 与秩 $r\ge7$ 的自由子群 $\Gamma$，在统一的 Dedekind 素理想估计下，有限商群 $E(\mathbb F_p)/\Gamma_p$ 的经验分布按同构类型在总变差中收敛，误差 $O_{E,\Gamma,\varepsilon}(X^{-\kappa_r+\varepsilon})$，其中 $\kappa_r=(r-6)/(6r+4)$。极限是实际 adelic 仿射像的 Haar 余核分布。它同时区分同阶但不同构的商群，也不要求一般 Artin 全纯性；不主张秩六结论。

**Theorem E (Appendix B).** For a non-CM $E/\mathbb Q$ and a free subgroup $\Gamma$ of rank $r\ge7$, the uniform Dedekind prime-ideal estimate gives convergence in total variation of the empirical isomorphism-type law of $E(\mathbb F_p)/\Gamma_p$, with error $O_{E,\Gamma,\varepsilon}(X^{-\kappa_r+\varepsilon})$, $\kappa_r=(r-6)/(6r+4)$. The limit is the cokernel law of Haar measure on the actual adelic affine image. This distinguishes nonisomorphic groups of the same order, needs no general Artin holomorphy, and makes no rank-six claim.

[证明 / Proof](paper/full-quotient.tex) · [有限回放 / Finite replay](scripts/verify_full_quotient.js) · [日志 / Log](scripts/verify_full_quotient.log). 从本目录执行 / From this directory: `node scripts/verify_full_quotient.js | diff - scripts/verify_full_quotient.log`. 回放只核对有限代数恒等式，不是素数渐近验证或 Lean 核验。 / The replay checks finite algebraic identities only. It does not verify the prime asymptotic or constitute a Lean proof.

## 主要结果 / Main results

对非 CM 椭圆曲线 $`E/\mathbb{Q}`$ 与秩 $`r`$ 自由子群 $`\Gamma \subset E(\mathbb{Q})`$，令 $`E_p = E(\mathbb{F}_p)`$、$`I_p = [E_p : \Gamma_p]`$、$`\pi_{E, \Gamma}(X) = \#\{p \le X : p \text{ good},\; I_p = 1\}`$，并将规范高二次型矩阵记为 $`Q_{ij} = \frac{1}{2}(\widehat{h}(P_i + P_j) - \widehat{h}(P_i) - \widehat{h}(P_j))`$（$`h_x = 2\widehat{h} + O_E(1)`$，$`R = \det Q`$）。 / For non-CM $`E/\mathbb{Q}`$ and a free subgroup $`\Gamma \subset E(\mathbb{Q})`$ of rank $`r`$, let $`I_p = [E_p : \Gamma_p]`$, $`\pi_{E, \Gamma}(X) = \#\{p \le X \text{ good} : I_p = 1\}`$, and $`R = \det Q`$ where $`Q_{ij} = \frac{1}{2}(\widehat{h}(P_i + P_j) - \widehat{h}(P_i) - \widehat{h}(P_j))`$.

```math
\pi_{E, \Gamma}(X) = D_\Gamma \operatorname{Li}(X) + O_{E, \Gamma, \varepsilon}\!\left(X^{1 - \kappa_r + \varepsilon}\right) \qquad \left(r \ge 7,\;\; \kappa_r = \frac{r - 6}{6r + 4},\;\; \kappa_7 = \frac{1}{46}\right),
```

```math
A_* = \frac{1}{4\sqrt{3}}, \qquad
15.016910 < m_6 := \min_{\operatorname{covol}(M)=1} \sum_{0 \neq v \in M} \lVert v \rVert^{-8} < 15.293571, \qquad
B_{\mathrm{cert}} = \frac{3 R^{1/6}}{4\pi \cdot 0.92498}, \qquad
C_{\mathrm{cert}} = A_*^{2/5} B_{\mathrm{cert}}^{3/5} \approx 0.881774\,C(R).
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem A** · 秩 $`r \ge 7`$ 完整幂余项渐近 | 对任意非 CM $`E/\mathbb{Q}`$ 与秩 $`r \ge 7`$ 自由子群 $`\Gamma`$，$`\pi_{E, \Gamma}(X) = D_\Gamma \operatorname{Li}(X) + O(X^{1 - \kappa_r + \varepsilon})`$（允许 $`D_\Gamma = 0`$），且 $`I_p`$ 分布紧（$`\lvert \Gamma_p \rvert \ge p/f(p)`$ 密度 1）；基于 Borel 商直线子域 $`F_\ell = K_\ell^N`$ 与 `cor:short` / Full power-saving asymptotic for all non-CM rank $`r \ge 7`$ without AHC, plus tightness of $`I_p`$ | [PDF §§2–4](paper/main.pdf) · [手稿 / Notebook §§2–4](MANUSCRIPT.md) |
| **Theorem B** · 秩 $`r = 6`$ 变分极值与 Cohn–Elkies 判据 | $`D_\Gamma > C_{\mathrm{cert}}(R)`$ 推出自然下密度正 $`\liminf \pi_{E,\Gamma}(X)/\pi(X) > 0`$；证明 $`A_* = 1/(4\sqrt{3})`$ 精确最优及径向核精确变分公式 $`C_* = A_*^{2/5} B_*^{3/5}`$；双侧有理证书 $`15.016910 < m_6 < 15.293571`$（收紧 $`11.82\%`$）；应用于 Rubinstein 秩 6 曲线 $`E : y^2 + y = x^3 - 277x + 4566`$（$`D_\Gamma > 47/48, C_{\mathrm{cert}}(E) < 0.225`$） / Optimal radial-kernel criterion for $`r = 6`$, Laguerre Sturm certificate & $`E_6`$ shell count, explicit verification on $`E`$ | [PDF §§5–6](paper/main.pdf) · [手稿 / Notebook §5](MANUSCRIPT.md) |
| **Theorem C** · 移动单点均值与双曲线显式 13 点 | 秩 $`d \ge 7`$ 薄族平均误差 $`O(X^{-1/46+\varepsilon} + 1/M)`$ 与修复后的 $`E'`$ 交换子群联合可容 14 点；在六维 $`E`$ 与 $`E'_6`$（$`E' : y^2 + y = x^3 - 1387x + 68046`$ 前六点）上，取 5 次族 $`P(t)`$ 于 $`t = 6, 12, \ldots, 78`$，证得 $`d_{13} = 0.2661848 > 0.263 > C_{\mathrm{cert}}`$，故并集正下密度、至少一点正上密度 / Thin-family average, repaired 14-point theorem on $`E'`$, and explicit 13-point theorem on **both** $`E`$ and $`E'_6`$ | [PDF §7](paper/main.pdf) · [手稿 / Notebook §10](MANUSCRIPT.md) |
| **Theorem D** · 任意 17 参数锐利定理与 16 点壁垒 | 在 $`E`$ 上由精确有理逆向 DP `(B4)` 证得**任意 17 个互异整数**满足 $`d_{17} = 0.2287758 > 0.225 > C_{\mathrm{cert}}(E)`$（至多 16 个例外）；构造显式 16 点配置给出 $`d_{13} = 0.2212190 < 0.2215 < C_*`$，证明 17 为 `(B1)+(A1)` 精确最小人数 / Arbitrary 17 distinct integers on $`E`$ (10x sharper than 169) proved sharp via explicit 16-point barrier | [PDF §8](paper/main.pdf) · [手稿 / Notebook §10](MANUSCRIPT.md) |
| **障碍与反模型 / Obstructions** | $`m_6 < \infty \implies C_* > 0`$ 阻断纯核法闭合 `(11.1)`；Hasse 小模模型与带符号多层有限群模型为逐特征界 Type-A 反例（真曲线 `(11.1)` 属 Type-B）；随机置换循环矩障碍阻断 $`X^{1/4}`$ 以下光滑除数将 13 降至 10 / Finite $`m_6`$ barrier, two characterwise countermodels, and random-permutation cycle-moment obstruction | [PDF §9](paper/main.pdf) · [手稿 / Notebook §§6–9, 11](MANUSCRIPT.md) |
| **确定性核验与百万普查 / Checks & scan** | 5 模块脚本：群恒等式（至 300,000 元）、15 次 Laguerre Sturm 证书、$`E_6`$ 壳枚举、饱和度与区间调节子、精确有理 DP 表、以及 $`p \le 2 \times 10^6`$ 确定性 C++20 普查（$`E`$: 148,931 好素数，$`E'`$: 148,930 好素数，$`\ell > p^{1/4}`$ 零失败） | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界 / Open boundaries**　对于任意给定秩 $`1 \le r \le 5`$ 的可容子群以及一般秩 6 的完整渐近公式（临界倍数窗 `(11.1)`：$`\#\{p \in (X/2, X] : \exists\, c p^{1/4} \le \ell \le C p^{1/4},\; \ell \mid I_p\} = o(\pi(X))`$），本文明确将其列为未解决的 Type-B 边界。13 点与 17 点单点定理给出的是“并集正自然下密度、至少一个固定点正自然上密度”，不能预先指认哪一个点，亦不自动升级为单点正自然下密度；同时本文不声称求得六维 Epstein 能量极小格的闭式解。 / Full density for general rank $`r \le 6`$ (specifically the critical window `(11.1)` at $`\ell \asymp p^{1/4}`$) remains open (Type B). The 13-point and 17-point theorems yield positive natural lower density for the union and positive natural upper density for at least one fixed candidate, without identifying the winning point or upgrading to single-point lower density; no closed form is claimed for the minimizing 6D Epstein lattice.

## 研究背景与证明方法 / Context and proof method

- **文献对比与精确区分 / Literature context (cutoff 2026-12-13)**：[Gupta–Murty (1986, *Compositio* 58, Thm 3)](https://www.numdam.org/item/CM_1986__58_1_13_0.pdf#page=4) 在 GRH 下对非 CM 秩 $`r \ge 18`$ 证明完整密度；[Gupta–Murty (1990, *Inventiones* 101, Thm 4 & §5)](https://mrammurty-ai.github.io/gupta-murty3.pdf#page=2) 在 GRH+AHC 下于 $`r \ge 11`$ 得完整密度，而在 $`r \ge 7`$ 仅给真子集密度 $`(1 - \log(20/9) - \varepsilon)\delta(\Gamma)`$（加 AHC 为 $`1 - \log(4/3)`$）——根源在于其分点子域保留了 $`1/\ell`$ 级不可求和小素数主项。另核对了 [Akbary–Ghioca–V. K. Murty](https://personal.math.ubc.ca/~dghioca/papers/lt_revision.pdf#page=2)、[Akbary–V. K. Murty](https://www.cs.uleth.ca/~akbary/npr.pdf#page=3)、[David–Wu (`0812.2860`)](https://arxiv.org/abs/0812.2860)、[Jones–Pappalardi–Stevenhagen (`2304.03964`)](https://arxiv.org/abs/2304.03964) 及 [Bhargava (`Hexagon 2610.00294v1`, CM 曲线)](https://hexagonmath.org/pdf/2610.00294v1#page=2)。截至 **2026-12-13** 的定向检索未发现同范围非 CM 秩 $`\ge 7`$ 完整幂余项公式、秩 6 最优 Cohn–Elkies 判据或同量词 13/17 点单点定理（检索阴性不作绝对排他性声明）。 / Gupta–Murty (1986) obtained full non-CM density for $`r \ge 18`$, and Gupta–Murty (1990) reached $`r \ge 11`$ with AHC while obtaining only a strict subset of density $`(1 - \log(20/9) - \varepsilon)\delta(\Gamma)`$ for $`r \ge 7`$ because their division-point subfield retained a non-summable $`1/\ell`$ main term. Targeted checks through **2026-12-13** found no matching non-CM rank $`\ge 7`$ full power-saving asymptotic, 6D Cohn–Elkies rank-6 criterion, or 13-/17-point theorems.
- **解析输入 / Analytic inputs**：直接使用已证 **Dedekind ERH**（OpenAI, Dec 2026, `384`, `ERH/main.tex` `cor:short` L11456–11639，已逐行复核其对变动域 $`L, F, C, x, \eta`$ 的绝对一致性，特别是覆盖 $`x < H_L^2`$ 的惯性群光滑化步骤）、Serre 开像定理、Fontaine 有限平坦群概形判别式界、Belabas–Friedman Weil–Poitou 显式公式及标准高度/Minkowski 几何（附注 `(10.1)` 另用已证 `383 Theorem A`）。 / Directly invokes established Dedekind ERH (`384`, `cor:short` L11456–11639, verified line-by-line for uniformity including inertia smoothing for $`x < H_L^2`$), Serre's open image theorem, Fontaine's discriminant bound, Weil–Poitou explicit formulas, and canonical height geometry (with `383 Theorem A` used only for the auxiliary order bound `(10.1)`).
- **核心机制 1：非正规 Borel 商直线恒等式（Theorem A）**：固定直线 $`L \subset V = E[\ell]`$，取 $`H = \operatorname{Stab}(L)`$ 与 $`N = \ker(H \to (V/L)^r \rtimes \mathrm{GL}(V/L))`$（$`[H:N] = k = \ell^r(\ell-1)`$），在非正规域 $`F_\ell = K_\ell^N`$ 上证明精确置换特征恒等式 $`\operatorname{Ind}_N^G 1 = k(1_{C_\ell} + \ell 1_{\{(I,0)\}})`$。因每个坏素数在 $`F_\ell`$ 上产生 $`k`$ 个一次素理想，直接套用 $`F_\ell`$ 与 $`K_\ell`$ 的 Dedekind ERH 即在 $`O(\ell\sqrt{X})`$ 误差内配得可求和主项 $`1/((\ell-1)\ell^r)`$，配以 3 个固定光滑权的二分尖截断与截断 Möbius 见证，在 $`\alpha = (r+4)/(6r+4)`$ 精确闭合于 $`\kappa_r = (r-6)/(6r+4)`$。
- **核心机制 2：六维双矩插值、精确极值与 Cohn–Elkies 证书（Theorem B）**：在固定窗口 $`Xe^{-H} < p \le X`$ 上保留 $`s_p = \ell_p / p^{1/4}`$，负二次矩用 Fontaine fppf 正合列 $`0 \to \mathcal{E}[\ell] \to \mathcal{G} \to (\mathbb{Z}/\ell\mathbb{Z})^6 \to 0`$ 配 4 步正弦向量帐篷核得到精确最优 $`A_* = 1/(4\sqrt{3})`$（Fejér–Riesz 证明最优）；正 $`4/3`$ 次矩借六维高斯 Poisson 求和归约为 Epstein 能量极小值 $`m_6`$，并以 Mellin 能量拆分、6 节点 Gauss–Laguerre 有理包络与 15 次伴随 Laguerre 多项式 Sturm 证书锁定 $`15.016910 < m_6 < 15.293571`$，以 Hölder 权 $`(2/5, 3/5)`$ 得出严格收紧 $`11.82\%`$ 的 $`C_{\mathrm{cert}}`$。
- **核心机制 3：六维交格降噪、饱和证书与逆向动态规划（Theorems C & D）**：将交格不等式 `(10.4)` 下移至六维得 $`k_i + k_j \le 8 \implies k_1 + k_2 + k_3 \le 12`$，从而只需 13 名小筛幸存者即可迫出原根；结合 8 次/5 次倍点比特区间调节子包络（无需浮点特征值）、全素层饱和证书与模 6 同余选取给出双曲线显式 13 点；对任意互异整数参数则用 $`s = 7, 5, 3, 2`$ 上的精确有理逆向 DP `(B4)` 压至 17 点，并以 16 点同余群聚配置证明 17 的精确锐度。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 的全部精确有理证书模块（Modules 1–4：群恒等式、15 次 Laguerre 线性求解与精确 Sturm 实根计数、$`E_6`$ 精确 $`LDL^t`$ 壳枚举、饱和度测量、区间调节子行列式与精确有理 DP）均为 **100% 纯 Python 标准库**（零 SymPy/NumPy 依赖），Module 5 内嵌可移植 C++20 源码（支持 `-fopenmp` 并行整数归约，自动回退单线程）扫描 $`p \le 2 \times 10^6`$。脚本已完成独立双回放 `cmp` 逐字节一致校验。LaTeX 预印本经 `latexmk` / `pdflatex` 零报错、零溢出框编译为 21 页 PDF。 / Modules 1–4 of `scripts/verify.py` use only the Python standard library (zero SymPy/NumPy dependencies) for all exact rational certificates, while Module 5 runs a portable deterministic C++20 prime scan up to $`X = 2 \times 10^6`$. It passed independent double-replay `cmp` verification, and the LaTeX preprint compiled cleanly to 21 pages with zero errors or overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`fe73cff48786e7d4a27afaa997e72eb773faba8acc50e81301bc8d259ba3c845`

- **核验范围 / Verification scope**：
  - **Module 1**：穷举验证 $`V^r \rtimes \mathrm{GL}_2(\mathbb{F}_\ell)`$ 商直线恒等式 $`W = 1_{C_\ell} + \ell 1_{\{e\}}`$（10 组至 300,000 元）、指数平衡 $`\alpha = (r+4)/(6r+4), \kappa_r = (r-6)/(6r+4)`$ 与 Weil–Poitou 系数 $`(\sqrt{3}/2, 7/12, \sqrt{3}/6, 1/12)`$。
  - **Module 2**：精确有理 $`16 \times 16`$ 求解与精确 Sturm 实根计数（两去因子多项式在 $`(0, \infty)`$ 实根数均为 `0`，$`g = 0.924980049580 > 0.92498`$，$`m_6 > 15.01691017`$）及 $`E_6`$ 精确 $`LDL^t`$ 壳枚举（原格 $`\le 28`$、对偶格 $`\le 60`$，归一和 `0.942021139`，$`m_6 < 15.29357048`$）。
  - **Module 3**：验证 $`E`$ 与 $`E'`$ 判别式、$`N_2, N_3, N_5 = 5, 7, 10`$、倍点比特数、小坐标穷举（$`E`$: 25 点最短 291 位；$`E'`$: 46 点最短 381 位）、$`Y = 2y+1`$ 独立全饱和测量（$`E`$: 9 素数 $`\ell \le 23`$；$`E'_6`$: 14 素数 $`\ell \le 43`$）、$`E'`$ 二下降秩 7 独立性，以及精确有理区间调节子（$`E`$: `det_lo = 2.483608 > 2.48`, `det_hi = 2.491001`, $`C_{\mathrm{cert}} < 0.225`$；$`E'_6`$: `det_hi = 12.118006`, $`C_{\mathrm{cert}} < 0.263`$）。
  - **Module 4**：精确有理验证 13 点下界 $`d_{13} = 0.2661848 > 0.263`$、$`s = 7, 5, 3, 2`$ 逆向 DP `(B4)` 得任意 17 点 $`d_{17} = 0.2287758 > 0.225`$、16 点锐度壁垒 `0.2212190 < 0.2213 < 0.2215 < C_*` 及基线 169 点检验。
  - **Module 5**：确定性 C++20 普查所有好素数 $`p \le 2,000,000`$——$`E`$（148,931 好素数）：满群生成率 **`98.3771%`**（146,514），$`\ell > p^{1/4}`$ 失败 **`0`** 例，$`[0.5, 2]p^{1/4}`$ 失败 **`0`** 例，13 点并集生成 **`48.8233%`**，单点逐一 **`43.89%–44.06%`**；$`E'`$（148,930 好素数）：满群生成率 **`99.1916%`**（147,726），$`\ell > p^{1/4}`$ 失败 **`0`** 例，13 点并集生成 **`49.0613%`**，单点逐一 **`44.09%–44.20%`**。
- **证明与形式化边界 / Proof & formalization status**：有限有理证书严格验证有限维常数、饱和性与调节子界，百万素数普查提供经验交叉检验；两者均不替代渐近解析证明或独立同行评议。本目录未做 Lean 4 形式化编译或公理审计。 / Exact rational checks certify all finite constants, saturation, and regulator bounds, while the prime scan provides empirical cross-checks; neither replaces the asymptotic proofs or independent peer review. No Lean 4 build or axiom audit has been performed for this folder.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件审稿验证、双推进升级、确定性核验与成稿时间。 / The table below records the hostile-referee audit, Push A/B upgrades, deterministic verification, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 敌对审稿、5 模块纯标准库证书与 $`2 \times 10^6`$ 普查 / Audit, exact certificates & prime scan | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 16:31 UTC+8 / 2026-12-13 08:31 UTC · 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与零警告编译 / Preprint drafting & clean compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 UTC+8 · 21 页，0 错误 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (21 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态及所引用的已证 Dedekind ERH 输入说明。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status and stated Dedekind ERH input when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026NonCMEllipticArtin,
  author = {{OurGoldbachProofs}},
  title  = {Non-CM Elliptic Artin Conjecture: Full Power-Saving Asymptotic for
            Rank at Least Seven, Optimal 6D Cohn--Elkies Criterion for Rank Six,
            and Explicit 13-Point / Sharp 17-Point Generation Theorems},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/14-non-cm-elliptic-artin-and-sharp-points}
}
```
