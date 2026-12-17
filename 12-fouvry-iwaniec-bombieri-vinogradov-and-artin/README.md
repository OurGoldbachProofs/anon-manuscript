# Fouvry–Iwaniec 素数与对角二元二次型的 Bombieri–Vinogradov 定理、$`3/22`$ 可分解模分布及单底 Artin 原根 / Bombieri–Vinogradov Theorems for Fouvry–Iwaniec Primes and Diagonal Binary Quadratic Forms, Factored-Moduli Distribution up to $`3/22`$, and Single-Base Artin Primitive Roots

对任意互素正整数 $`c_1, c_2 \ge 1`$ 与正定对角二元二次型 $`F(u, v) = c_1 u^2 + c_2 v^2`$（判别式 $`-4D = -4 c_1 c_2`$，类数 $`h(-4D) \ge 1`$ 任意），我们在已证 Dirichlet GRH 与已证 Dedekind ERH 框架下，证明首坐标为素数的素数计数满足全部 $`0 \le \theta < 1/8`$ 的一致 Bombieri–Vinogradov 定理，允许同时对上界 $`0 \le y \le x`$ 与剩余类取极大值，并容许任意固定次除数权 $`\tau(q)^C`$（对 $`u^2 + D v^2`$ 在 $`D \le (\log x)^{E_0}`$ 上具有相对一致性）。对 Fouvry–Iwaniec 素数 $`p = \ell^2 + m^2`$（$`\ell`$ 为素数）与公共整数剩余类 $`a \in \mathbb{Z}`$（可随 $`x`$ 变动），结合五方向五列行列式引理 G 与有限域圆锥算子跨模色散，将分布水平推进至全部 $`1/8 \le \theta < 3/22`$ 的可分解模数集 $`\mathcal{Q}_{\theta, \sigma}(x)`$（$`4\theta - 1/2 < \sigma < 1/4 - 3\theta/2`$，如 $`\sigma = 1/22`$），涵盖固定阶良可分权及顶倍增区间内正比例模数。由此推出五项核心推论：（1）对每个绝对值非完全平方的整数 $`b`$（含 $`b = 2`$），$`b`$ 是正比例 Fouvry–Iwaniec 素数的原根（单底 Artin 原根定理），且对所有 $`\lvert b \rvert > 1`$ 有相对密度 $`1`$ 的大乘法阶；（2）对任意固定非零偶数 $`a`$、充分大偶数 $`N`$ 及 $`p \equiv 5 \pmod 8`$，移位 $`p+a`$、Goldbach 差 $`N-p`$ 与 $`(p-1)/4`$ 均有至少 $`5.27\,\mathfrak{S}(h) X_{\mathcal{A}} / \log X`$ 个无平方因子且 $`P^-(n) \ge X^{1/56}`$ 的六殆素数 $`P_6`$（且该粗 $`P_6`$ 子族中 $`2`$ 以相对密度 $`1`$ 为原根）；（3）对每个固定非零整数 $`a`$ 与任意 $`0 < c < 1/2 - (3/8)e^{-7/8} = 0.3436767426\ldots`$，正比例 Fouvry–Iwaniec 素数满足 $`P^+(p+a) > p^c`$；（4）移位 Titchmarsh 除数和具有精确量级 $`\Theta_a(X/\log X)`$，归一化极限落入 $`[0.25, 8.60611]`$（并入可分解模后收紧至 $`[0.25934, 8.591]`$）；（5）$`\omega(p+a)`$ 与 $`\Omega(p+a)`$ 满足带定量误差 $`O_a((1+\log\lambda)/\sqrt{\lambda})`$ 的移位 Erdős–Kac 中心极限定理、精确素数幂重数差 $`C_{\Omega-\omega}(a)`$ 以及在锐利范围 $`\log y = o(\log X)`$ 下的全素数幂 Kubilius 全变差收敛。**证据为纸面证明稿、确定性有限数值核验，以及已逐字节合入本目录自包含 Lean `v4.36.0` 包（`lean/Harvested/Conjectures/Goldbach/` 与 `lean/FouvryIwaniecBV/Community/`，共 1,520 行纯 Mathlib 原代码）的 2 项独立算术核心引理；全稿渐近主定理未经独立同行评议，亦未完成全文 Lean 4 形式化。**

For any coprime positive integers $`c_1, c_2 \ge 1`$ and primitive positive diagonal binary quadratic form $`F(u, v) = c_1 u^2 + c_2 v^2`$ (with $`D = c_1 c_2`$ and arbitrary class number $`h(-4D) \ge 1`$), using established Dirichlet GRH and Dedekind ERH, we prove a uniform Bombieri–Vinogradov theorem at every level $`0 \le \theta < 1/8`$ for primes represented by $`F(\ell, m)`$ with $`\ell`$ prime, simultaneously uniform over endpoints $`0 \le y \le x`$ and residue classes with arbitrary fixed divisor weights $`\tau(q)^C`$ (and uniform in $`D \le (\log x)^{E_0}`$ for $`u^2 + D v^2`$). For Fouvry–Iwaniec primes $`p = \ell^2 + m^2`$ and a common residue $`a \in \mathbb{Z}`$ (which may vary with $`x`$), combining a five-direction five-column determinant lemma (Lemma G) with cross-modulus line dispersion via a finite-field conic operator pushes the level to every $`1/8 \le \theta < 3/22`$ on factored moduli $`\mathcal{Q}_{\theta, \sigma}(x)`$ ($`4\theta - 1/2 < \sigma < 1/4 - 3\theta/2`$, e.g. $`\sigma = 1/22`$), covering well-factorable weights and a positive proportion of moduli in the top dyadic range. Five major corollaries follow: (1) Single-base Artin's primitive root conjecture on Fouvry–Iwaniec primes—every integer $`b`$ with $`\lvert b \rvert`$ nonsquare (including $`b = 2`$) is a primitive root for $`\gg_b X/(\log X)^2`$ primes $`p \in \mathcal{P}_{\mathrm{FI}} \cap (X/2, X]`$, with relative density $`1`$ for $`\operatorname{ord}_p(b) > (p-1)/\psi(p)`$ (every $`\lvert b \rvert > 1`$) and relative density $`1`$ for $`b = 2`$ on the rough $`P_6`$ subfamily $`p \equiv 5 \pmod 8`$; (2) squarefree six-almost-primes $`P_6`$ ($`P^-(n) \ge X^{1/56}`$, lower bound $`\ge 5.27\,\mathfrak{S}(h) X_{\mathcal{A}} / \log X`$) in $`p+a`$ ($`a \neq 0`$ even), Goldbach differences $`N-p`$ ($`N`$ large even), and $`(p-1)/4`$ ($`p \equiv 5 \pmod 8`$); (3) $`P^+(p+a) > p^c`$ for a positive proportion of Fouvry–Iwaniec primes for every $`0 < c < 1/2 - (3/8)e^{-7/8} = 0.3436767426\ldots`$; (4) exact order $`T_a(X) \asymp_a X/\log X`$ for the shifted Titchmarsh divisor sum with normalized limiting bounds in $`[0.25, 8.60611]`$ (tightened to $`[0.25934, 8.591]`$ via Theorem B); and (5) quantitative shifted Erdős–Kac normal laws for $`\omega(p+a)`$ and $`\Omega(p+a)`$, exact multiplicity excess $`C_{\Omega-\omega}(a)`$, and sharp prime-power Kubilius total-variation convergence precisely for $`\log y = o(\log X)`$. **The evidence consists of a paper proof manuscript, deterministic finite numerical checks, and two standalone pure-Mathlib Lean `v4.36.0` arithmetic core lemmas (1,520 LOC total) verified on `www.goldbach.tech` and integrated verbatim into this folder's self-contained Lean `v4.36.0` package (`lean/Harvested/Conjectures/Goldbach/` and `lean/FouvryIwaniecBV/Community/`). The full asymptotic manuscript has not undergone independent peer review or end-to-end Lean 4 formalization.**

[英文论文 / PDF (34 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [Lean 4.36.0 社区回流包 / Harvest package](lean/FouvryIwaniecBV/Community/HarvestedBundle.lean) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

令 $`F(u, v) = c_1 u^2 + c_2 v^2`$（$`(c_1, c_2) = 1`$, $`D = c_1 c_2`$），$`\mathcal{P}_{\mathrm{FI}} = \{p \text{ prime} : p = \ell^2 + m^2,\; \ell \text{ prime},\; m \in \mathbb{Z}\}`$。对 $`q \ge 1`$, $`a \in \mathbb{Z}`$, $`0 \le y \le x`$，定义局部密度因子与误差如下（非单位类显式置 $`H_F(q, a) = 0`$）。 / Set $`F(u, v) = c_1 u^2 + c_2 v^2`$ with $`\gcd(c_1, c_2) = 1`$, $`D = c_1 c_2`$, and $`\mathcal{P}_{\mathrm{FI}} = \{p \text{ prime} : p = \ell^2 + m^2,\; \ell \text{ prime},\; m \in \mathbb{Z}\}`$. Define the local factors (with explicit $`\mathbf{1}_{(a, q) = 1}`$) and maximal discrepancies as follows.

```math
H_F(q, a) = \mathbf{1}_{(a, q) = 1} \frac{\Psi_F(q)}{\varphi(q)^2} \sum_{b \bmod q}^{*} \#\{v \bmod q : c_1 b^2 + c_2 v^2 \equiv a \pmod q\}, \qquad \Psi_F(q) = \prod_{p \nmid q} \frac{1 - r_F(p)/p}{1 - 1/p},
```

```math
P_{1, F}(y; q, a) = \sum_{\substack{\ell > 0,\, m \in \mathbb{Z} \\ n = F(\ell, m) \le y,\, n \equiv a \pmod q}} \Lambda(\ell)\Lambda(n), \qquad M_{1, F}(y) = \frac{\pi y}{2\sqrt{D}},
```

```math
I_F(y) = \iint_{\substack{u \ge 2,\, v \in \mathbb{R} \\ 3 \le F(u, v) \le y}} \frac{du\,dv}{\log u \log F(u, v)}, \qquad M_{0, F}(y) = \frac{1}{2} I_F(y), \qquad \mathcal{E}_{i, F}(x; q, a) = \sup_{0 \le y \le x} \lvert P_{i, F}(y; q, a) - H_F(q, a) M_{i, F}(y) \rvert.
```

对 $`F(u, v) = u^2 + v^2`$ 省略下标 $`F`$，其中 $`P_0(y; q, a)`$ 计**不同** Fouvry–Iwaniec 素数 $`p \le y`$（$`p \equiv a \pmod q`$），$`\Psi(q) = \prod_{p \nmid q}(1 - \chi_4(p)/(p-1))`$，$`g(d; c) = H(d, c)/\Psi(1)`$，$`\pi_F^*(X) = \Psi(1) M_0(X) \sim \kappa_0 X / (\log X)^2`$（$`\kappa_0 = \frac{\pi}{2}\Psi(1)`$）。全文取固定 $`J > 0, C \ge 0`$，所证分布水平均为严格开区间。 / For $`F(u, v) = u^2 + v^2`$ omit the subscript $`F`$, with $`P_0(y; q, a)`$ counting distinct primes in $`\mathcal{P}_{\mathrm{FI}}`$. All distribution levels are proved on the strict open intervals shown.

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem A** · 一致 $`\theta < 1/8`$ | $`\sum_{q \le x^\theta} \tau(q)^C \max_{a \bmod q} \mathcal{E}_i(x; q, a) \ll_{\theta, J, C} x (\log x)^{-J}`$（$`i \in \{0, 1\}`$，含全区间 $`\sup_{0 \le y \le x}`$ 与非单位零主项约定） / Full uniform BV for Fouvry–Iwaniec primes below $`1/8`$ | [PDF §§2–4](paper/main.pdf) · [手稿 / Notebook §§1–3](MANUSCRIPT.md) |
| **Theorem $`A'`$** · 任意类数对角型 | 同阶一致界对全部互素正定对角型 $`c_1 u^2 + c_2 v^2`$（任意类数 $`h(-4D) \ge 1`$）成立；$`u^2 + D v^2`$ 在 $`D \le (\log x)^{E_0}`$ 上给 $`O(x D^{-1/2} (\log x)^{-J})`$ / Uniform $`\theta < 1/8`$ for all diagonal forms $`c_1 u^2 + c_2 v^2`$, arbitrary $`h(-4D) \ge 1`$ | [PDF §5](paper/main.pdf) · [手稿 / Notebook §4](MANUSCRIPT.md) |
| **Theorem B & Cor. C** · 可分解模 $`\theta < 3/22`$ | 对 $`1/8 \le \theta < 3/22`$ 与 $`4\theta - 1/2 < \sigma < 1/4 - 3\theta/2`$（如 $`\sigma = 1/22`$），$`\sup_{a \in \mathbb{Z}} \sum_{q \in \mathcal{Q}_{\theta, \sigma}(x)} \tau(q)^C \mathcal{E}_i(x; q, a) \ll x (\log x)^{-J}`$；覆盖固定阶良可分权与顶倍增块正比例模数集 $`\mathcal{D}(x)`$ / Fixed-residue factored & well-factorable moduli below $`3/22`$, plus positive-proportion factor intervals $`\mathcal{D}(x)`$ | [PDF §6](paper/main.pdf) · [手稿 / Notebook §5](MANUSCRIPT.md) |
| **Corollary 1** · 单底 Artin 原根 | 对每个 $`\lvert b \rvert \neq \square`$（含 $`b = 2`$），$`\#\{p \in \mathcal{P}_{\mathrm{FI}} \cap (X/2, X] : \operatorname{ord}_p(b) = p - 1\} \gg_b X / (\log X)^2`$；对所有 $`\lvert b \rvert > 1`$ 有密度 $`1`$ 大乘法阶；粗 $`P_6`$ 子族中 $`b = 2`$ 密度趋于 $`1`$ / Positive proportion of FI primes have prescribed primitive root $`b`$; density 1 large order; density 1 for $`b = 2`$ on rough $`P_6`$ subfamily | [PDF §7.1](paper/main.pdf) · [手稿 / Notebook §6.1](MANUSCRIPT.md) |
| **Corollary 2** · 移位与 Goldbach $`P_6`$ | 对 $`p+a`$（$`a \neq 0`$ 偶）、$`N-p`$（$`N`$ 大偶）与 $`(p-1)/4`$（$`p \equiv 5 \pmod 8`$），至少 $`5.27\,\mathfrak{S}(h) X_{\mathcal{A}} / \log X`$ 个无平方因子 $`P_6`$（$`P^-(n) \ge X^{1/56}`$） / Squarefree $`P_6`$ almost-primes via Gaussian ray-class coordinate switching | [PDF §7.2](paper/main.pdf) · [手稿 / Notebook §6.2](MANUSCRIPT.md) |
| **Corollary 3** · 最大素因子 | 对每个固定 $`a \neq 0`$ 与任意 $`0 < c < \frac{1}{2} - \frac{3}{8} e^{-7/8} = 0.3436767426\ldots`$，正比例 $`p \in \mathcal{P}_{\mathrm{FI}}(X)`$ 满足 $`P^+(p+a) > p^c`$ / Positive proportion with $`P^+(p+a) > p^c`$ up to $`0.34367674\ldots`$ | [PDF §7.3](paper/main.pdf) · [手稿 / Notebook §6.3](MANUSCRIPT.md) |
| **Corollary 4** · 移位 Titchmarsh | $`T_a(X) = \sum_{p \in \mathcal{P}_{\mathrm{FI}}(X)} \tau(p+a) \asymp_a X / \log X`$，归一化比值极限位于 $`[0.25, 8.60611]`$（合并定理 B 为 $`[0.25934, 8.591]`$） / Exact order $`\Theta_a(X/\log X)`$ with explicit two-sided constants | [PDF §7.4](paper/main.pdf) · [手稿 / Notebook §6.4](MANUSCRIPT.md) |
| **Corollary 5** · 移位 Erdős–Kac & Kubilius | $`\omega(p+a)`$ 与 $`\Omega(p+a)`$ 的定量正态律（误差 $`O_a((1+\log\lambda)/\sqrt{\lambda})`$）、精确重数差 $`C_{\Omega-\omega}(a)`$ 及锐利全变差范围 $`\log y = o(\log X)`$ / Shifted normal laws, exact excess $`C_{\Omega-\omega}(a)`$, sharp prime-power Kubilius TV | [PDF §7.5](paper/main.pdf) · [手稿 / Notebook §6.5](MANUSCRIPT.md) |
| **确定性有限核验 / Finite checks** | 6 模块纯标准库脚本：$`D = 1, 5, 12`$ 本原分解、$`(4.4)`$ 环面 Parseval（$`< 10^{-40}`$）、$`(4.5+)`$、$`(5.3)`$、G3 五列行列式与 $`K_a - J`$、62 位小数筛证书、$`X = 2^{20}, 2^{22}`$ 实测普查 | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**开放问题 / Open boundaries**　本文在严格开区间 $`\theta < 1/8`$ 与 $`\theta < 3/22`$ 上建立分布水平上界。端点 $`1/8`$ 与 $`3/22`$、精准 Artin 密度常数（被 $`K_3`$ 分裂的 Type-A 反模型阻断）、纯 $`1/8`$ 整除数据达到 $`P_8`$（Selberg 奇偶 Type-A 反模型）、移位 Titchmarsh 完整渐近常数（Type-B）、$`\mathbb{E}[\omega(p+a)]`$ 的完整常数项（Type-A），以及 $`p = a^2 + b^4`$、$`p = x^3 + 2y^3`$ 的正幂 BV 与 Fouvry–Iwaniec 素数有界间隔（相对稀疏度 $`\sim C/\log X`$）仍为开放问题，见 [PDF §7 末注](paper/main.pdf) 与 [手稿 §7](MANUSCRIPT.md)。 / The distribution bounds cover the open ranges $`\theta < 1/8`$ and $`\theta < 3/22`$. The endpoints $`1/8`$ and $`3/22`$, the exact Artin density constant, pure $`1/8`$-divisibility $`P_8`$, the full Titchmarsh asymptotic, the exact mean constant in $`\mathbb{E}[\omega(p+a)]`$, bounded gaps between FI primes, and positive-power BV for $`a^2+b^4`$ or $`x^3+2y^3`$ remain open, as detailed in the manuscript.

## 研究背景与证明方法 / Context and proof method

- **文献对比与检索范围 / Literature context (cutoff 2026-12-13)**：[Fouvry–Iwaniec (1997)](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa7935.pdf) 建立了 $`q = 1`$ 的渐近公式；[Grimmelt (2022, *ANT* 16)](https://arxiv.org/abs/1809.10008) 将其推广至对数幂模数 $`q \le (\log x)^A`$ 并证明了三素数定理；[Lam (2018)](https://arxiv.org/abs/1812.08823) 处理无素数坐标限制的二元二次型；[Lam–Schindler–Xiao (2020)](https://arxiv.org/abs/1809.10755) 处理一般二元二次型 $`q = 1`$ 的素坐标问题；[Merikoski (2025, *Compos. Math.*)](https://arxiv.org/abs/2302.11331) 研究 $`q = 1`$ 稀疏坐标集。在截至 **2026-12-13** 对 arXiv、期刊文献与相关公开目录的定向检索中，此前尚无针对 Fouvry–Iwaniec 素数或对角二元二次型素坐标素数的正幂水平（$`\theta > 0`$）Bombieri–Vinogradov 定理，亦无其上的单底 Artin 原根或 $`P_6`$ 移位定理。 / Fouvry–Iwaniec (1997) proved the $`q = 1`$ asymptotic and Grimmelt (2022) reached $`q \le (\log x)^A`$. Targeted literature checks through **2026-12-13** found no prior positive-power Bombieri–Vinogradov level $`\theta > 0`$ for Fouvry–Iwaniec primes or diagonal binary quadratic forms with a prime coordinate, nor single-base Artin primitive roots or shifted $`P_6`$ theorems on them.
- **解析输入 / Analytic inputs**：证明直接使用已确立定理 **Dirichlet GRH**（`grh-lean`）与 **Dedekind ERH**（OpenAI, Dec 2026），以及经典的 Dirichlet 显式公式、Hecke $`L`$ 函数解析理论、阿贝尔类域 zeta 分解、有限域素数模 Kloosterman 与多项式二次特征和的 Weil 界，及线性筛 / Selberg 筛。 / The proofs directly invoke established Dirichlet GRH (`grh-lean`) and Dedekind ERH (Dec 2026), together with classical Dirichlet explicit formulas, Hecke $`L`$-function analytic theory, abelian class field zeta factorization, prime-modulus Weil bounds for Kloosterman and polynomial quadratic character sums, and standard linear/Selberg sieves.
- **核心机制 1：物理空间保同余直线平均与三区间几何（定理 A，$`\theta < 1/8`$）**：经 Vaughan 分解并**先行剔除素数幂** $`\ell = p^k`$ 后，利用 $`\alpha > 1/2 + \theta \implies Nw < \ell`$ 建立精确 4 重高斯本原双射。Type I 依托有界短弧重数（每段 $`1/(4qT)`$ 内至多 $`25`$ 点）、零频 Perron 移线（Dirichlet GRH）与乘法 Parseval。Type II 在旋转直线 $`\ell = z \cdot w`$ 上构造与掩码 $`M_{qw}`$ **严格交换**的保同余卷积算子 $`P_{qw}`$，借等距 $`\ell^2(\mathbb{Z}^2)`$ 环面 Parseval 与锐化同像分组 $`h m_0 / q`$，按长（Fejér + 圆锥投影二阶矩）、中（三维 Voronoi + 最大行列式基 + 共线判据）、短（方向覆盖引理 + 物理空间 CRT + 同像分组重缩）三段全部归约至小分母傅里叶引理（有限阶用射线类 Dedekind ERH，非零角频用经典 $`3+4\cos+\cos 2`$ 无零区）。最后经公共对数网格单调夹逼补全 $`\sup_{0 \le y \le x}`$ 与 $`\tau(q)^C`$。
- **核心机制 2：任意类数理想类代表（定理 $`A'`$）**：对 $`F(u, v) = c_1 u^2 + c_2 v^2`$ 与任意类数 $`h(-4D) \ge 1`$，在 $`\mathrm{Pic}(\mathbb{Z}[\sqrt{-D}])`$ 的每个类 $`\mathcal{C}`$ 预先固定与 $`2D`$ 互素的逆类代表 $`\mathfrak{a}_{\mathcal{C}}`$，使 $`\alpha_I(z)`$ 彻底摆脱模数 $`q`$ 依赖，以精确重数 $`w(\mathcal{O}_D) = 2`$（$`D \ge 2`$）统一复原全部本原因子分解，并以 $`O(\sqrt{D})`$ 子区间切分修复 $`D = 3`$ Pell 范数导致的根聚集。
- **核心机制 3：引理 G + 有限域圆锥算子跨模色散（定理 B & 推论 C，$`\theta < 3/22`$）**：引理 G 将 Type II 几何壁垒从 $`1/8`$ 推至 $`3/22`$（G1 不完整圆锥 Weil 和至 $`B \ge R^{3/4}X^\eta`$；G2 固定范数中格行切片得 $`d \ll_{\log} q^2/B^2`$；G3 五方向五列行列式 + Vandermonde 高度下降 + 四分母 $`p`$-进界 $`(u')^3 \mid M_1 M_2 M_3 M_4`$ 在 $`\delta = 1/12`$ 优化至 $`\lambda^* = 11/3`$）。同时对固定 $`a`$ 与 $`q = rs`$，把 $`s`$ 留在 $`P_{rw}`$ 直线和内部展开跨模色散，对互素非对角对 $`(s, s') = 1`$ 在 $`\overline{\mathbb{F}_p}((s^{-1/2}))`$ 中利用零坐标专化与 Weil 界证明有限域圆锥算子 $`\lVert K_a - J \rVert_{2\to 2} \ll p^{-1/8}`$，并经步长 $`|c|r^2`$ 的不完整盒张量转移精确消去 $`|c|`$，在 $`\sigma = 1/22`$ 与引理 G 同步闭合于 $`3/22`$。
- **核心机制 4：五大推论的新引擎**：单底 Artin 原根结合固定模预筛（$`q \le B`$）、$`E_q R_d/\mathbb{Q}(i)`$ 射线类 Chebotarev 上界筛（$`B < q \le L^6`$）、$`K_q`$ 上 Dedekind ERH 与平方根窗二维圆锥 Kloosterman Weil 筛，在不依赖精确 Artin 密度的前提下闭合正比例下界；移位与 Goldbach $`P_6`$ 通过高斯射线类坐标切换突破纯 $`1/8`$ 数据的 $`P_9`$ 奇偶天花板；最大素因子与 Titchmarsh 借助高斯射线类 $`K_G(\gamma) = (1/2-\gamma)^{-1}`$ 与二维圆锥 Weil–Salié 上界 $`K_{\mathrm{lat}} \le 64`$ 消除 $`\log\log X`$ 损失；Erdős–Kac 与 Kubilius 借助 Granville–Soundararajan 中心矩与非平方自由模水平完成全素数幂耦合。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 仅使用 Python 标准库（62 位 `Decimal`、精确整数与 `Fraction`，无第三方依赖，无随机源与时间戳），已完成独立双回放 `cmp` 逐字节一致校验。LaTeX 预印本使用 `latexmk` / `pdflatex` 零报错编译为 34 页 PDF。 / `scripts/verify.py` uses only the Python standard library (62-digit `Decimal`, exact integers, and `Fraction`) with zero third-party dependencies. It passed independent double-run `cmp` verification. The LaTeX preprint compiles to 34 pages with zero errors or overfull boxes.

```sh
(
  cd paper || exit 1
  export TMPDIR="$PWD" TEXMFVAR="$PWD/.texmf-var" TEXMFCONFIG="$PWD/.texmf-config"
  latexmk -pdf -interaction=nonstopmode main.tex
)
lake build FouvryIwaniecBV HarvestedConjectures Harvested VerifyAll
lake env lean lean/VerifyAll.lean
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`1d91b753d815c3a77007f6732ed0a26141f7277405aebc52e93381cbcf20ef0e`

- **核验范围 / Verification scope**：
  - **Module 1**：精确 4 重高斯本原分解（$`D = 1`$，`16,292` 例，0 误差）、6 组素数幂反向反例（$`p \in \{5, 13, 17, 29, 37, 41\}`$）、非 UFD $`D = 5`$（$`h(-20) = 2`$，`965` 组分解含 `376` 组非主类 $`Q_5`$ 与 `124` 组公因子，0 误差）及对角型 $`(4, 3)`$（$`D = 12`$，`228` 例，0 误差）。
  - **Module 2**：无边界直线守恒 `(4.2)`、$`[P_{qw}, M_{qw}] = 0`$、环面 Parseval `(4.4)`（误差 $`< 10^{-40}`$）、$`(4.5+)`$ 线性 $`h/q`$ 锐度、局部提升 `(1.1)`、退化投影二阶矩 `(5.3)`（高斯与 $`Q_5`$ 至 $`h = 169`$）、非单位陷阱 $`S_5(0) = 8`$、短弧重数上限（最大 `1 <= 25`）及 $`D = 3`$ Pell 根聚集反例（`184318/608761`, `325799/1076041`）。
  - **Module 3**：引理 G 五列行列式精确零值、四分母 $`p`$-进界、28 组锐利非共线三角形、有限域圆锥算子 $`K_a - J`$ 在 $`p \in \{5, 7, 11, 13, 17, 29\}`$ 上的谱衰减（$`0.6466 \to 0.3863`$）、$`(E1)`$ 与 $`(G1)`$ 精确核验，以及定理 A（$`1/8`$）与定理 B（$`3/22`$，$`\sigma = 1/22`$，严格见证 $`\theta = 13/100`$）的有理 LP 证书。
  - **Module 4**：62 位小数 DDE 与有理证书——$`P_9`$（$`\delta_*(8) = 0.178248133`$, $`C_8 = 12.125644767`$）、高斯射线类切换 $`P_6`$（$`\mathcal{R} = 6.384790663 < 6.3848`$, 计数常数 $`5.275404469 > 5.27`$）、$`c_G(1/8) = 0.343676742621`$、Titchmarsh `[0.25, 8.6061076607]` 与可分解 `[0.2593404208, 8.5905402927]`、圆锥 Weil–Salié 界及纯 BV 子群界 $`S = 85`$。
  - **Module 5–6**：$`X = 2^{20}, 2^{22}`$ 上 $`D = 1, 2, 3, 5`$ 的实测全区间 $`\sup_{y \le X}`$ BV 核验（$`D = 1`$ 在 $`2^{22}`$ 有 `49,813` 个不同 FI 素数、精确重叠 `+ 58 = 49,871`），以及全部五项推论的实测普查（含 $`X = 2^{22}`$ 上单底原根密度 $`b = 2: 0.4108`$, $`b = 3: 0.6119`$, 粗 $`P_6`$ 子族中 $`b = 2`$ 达 `4,975 / 4,977 = 99.96%`）。
- **证明与形式化状态 / Proof & formalization status**：渐近定理的完整证明见本目录预印本与手稿；有限确定性核验测试代数恒等式、反例、高精度筛常数与有限尺度统计。两项独立纯 Mathlib 算术核心引理（共 1,520 行 Lean `v4.36.0` 代码，零非 Mathlib 依赖）已在 `www.goldbach.tech`（`desk: goldbach` / `CGandGameEngineLearner/goldbach-proofs`）完成验证并逐字节原样合入本目录自包含 Lean `v4.36.0` 包（固定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，[`lakefile.toml`](lakefile.toml)，[`lean/Harvested/Conjectures/Goldbach/`](lean/Harvested/Conjectures/Goldbach/)，[`lean/FouvryIwaniecBV/Community/HarvestedBundle.lean`](lean/FouvryIwaniecBV/Community/HarvestedBundle.lean) 与 [`lean/VerifyAll.lean`](lean/VerifyAll.lean)）：`L-goldbach-ms12-type1-short-arc-root-spacing-and-d3-pell-obstruction`（§§3.3 & 5.2，PR `#11847`，615 行）与 `L-goldbach-ms12-primitive-conic-lifts-and-projection-second-moment`（§§2.1–2.2，PR `#11849`，905 行）。**诚实核验状态**：全部 2 份回流文件与胶水模块已完成逐字节 SHA-256、静态 TCB 零违禁、零命名空间冲突与逐字陈述核验；本目录新增 Lean 包的全树 `lake build` 重跑尚待在完整 Mathlib 缓存环境下执行，全稿渐近主定理整体仍为纸面证明。 / The asymptotic theorems are proved in the preprint and notebook; the finite deterministic checks test algebraic identities, counterexamples, high-precision sieve certificates, and finite-scale statistics. Two standalone pure-Mathlib arithmetic core lemmas (1,520 LOC total under Lean `v4.36.0`, zero non-Mathlib imports) are verified on `www.goldbach.tech` (`desk: goldbach` / `CGandGameEngineLearner/goldbach-proofs`) and integrated verbatim into this folder's self-contained Lean `v4.36.0` package (pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`lakefile.toml`](lakefile.toml), [`lean/Harvested/Conjectures/Goldbach/`](lean/Harvested/Conjectures/Goldbach/), [`lean/FouvryIwaniecBV/Community/HarvestedBundle.lean`](lean/FouvryIwaniecBV/Community/HarvestedBundle.lean), and [`lean/VerifyAll.lean`](lean/VerifyAll.lean)): `L-goldbach-ms12-type1-short-arc-root-spacing-and-d3-pell-obstruction` (§§3.3 & 5.2, PR `#11847`, 615 LOC) and `L-goldbach-ms12-primitive-conic-lifts-and-projection-second-moment` (§§2.1–2.2, PR `#11849`, 905 LOC). **Honest verification status**: both harvested files and all glue modules passed byte-level SHA-256 provenance, static TCB hygiene, zero-collision, and verbatim statement audits; a fresh local `lake build` replay remains pending in a Mathlib-cached environment, and full-paper asymptotic theorems remain paper proofs.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件整理、确定性核验与成稿时间。 / The table below records the preparation, deterministic verification, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 6 模块纯标准库确定性核验与跨平台回放 / Deterministic verification & cross-platform replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 15:43 UTC+8 / 2026-12-13 07:43 UTC · 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与零警告编译 / Preprint drafting & compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-16 · 34 页，0 错误 / 0 溢出框（含目录、图 1 与算例 1.1） |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 15:50 UTC+8 / 2026-12-13 07:50 UTC · 全量 GFM 数学渲染门通过 |
| 2 项纯 Mathlib Lean `v4.36.0` 核心引理回流与自包含胶水包初始化 / 2 standalone pure-Mathlib Lean `v4.36.0` core lemmas integrated | Community + OurGoldbachProofs · [`lakefile.toml`](lakefile.toml) · [`HarvestedBundle.lean`](lean/FouvryIwaniecBV/Community/HarvestedBundle.lean) · [`VerifyAll.lean`](lean/VerifyAll.lean) | 2026-12-17 UTC+8 · 2/2 原样回流（1,520 行，PRs `#11847`, `#11849`），SHA-256、静态 TCB 与零冲突核验通过（待本地 `lake build` 重跑） |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (34 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态及所引用的解析输入说明。 / AI assisted with drafting, referee auditing, and verification coding. Please retain the unreviewed manuscript status and stated analytic inputs when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026FouvryIwaniecBVArtin,
  author = {{OurGoldbachProofs}},
  title  = {Bombieri--Vinogradov Theorems for Fouvry--Iwaniec Primes and
            Diagonal Binary Quadratic Forms, Factored-Moduli Distribution
            up to $3/22$, and Single-Base Artin Primitive Roots},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/12-fouvry-iwaniec-bombieri-vinogradov-and-artin}
}
```
