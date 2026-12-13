# 数域移动 AP 双点 Kubilius 耦合、全尺度 EPS 上界与高斯整数二维短盒 MRT 研究 / Number-Field Moving-AP Two-Point Kubilius Coupling, All-Scales EPS Upper Bounds, and 2D Short-Box Gaussian MRT

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Derivations](MANUSCRIPT.md) · [核验脚本 / Checks](scripts/verify.py) · [输出 / Log](scripts/verify.log)

**中文摘要。** 固定次数 $`n`$ 的数域 $`K`$ 和有界正体积 Minkowski Lipschitz 域 $`\mathcal B`$。在 $`X^{1/n}\mathcal B`$ 中，对 $`N\mathfrak a\le X^{1/4}`$ 的任意剩余类和任意位移，范数至 $`X^{1/(10^5nU)}`$ 的双点素理想赋值与独立局部对相差总变差 $`O_{K,\mathcal B}(\ell^{-10})`$，其中 $`\ell=\log X,\ U=\log\ell`$。无同余限制、位移一时，全尺度完整计数的任意差值和联合单点概率分别为 $`O(U^{-1/2})`$ 和 $`O(U^{-1})`$，截断计数有局部极限定理。在下述非拟态条件下，高斯短盒加法频率上确界置于空间平均之外时得到 $`O_B(L^{-.91})`$，适用 $`\exp(L^{.99})\le D\le X`$。高斯 Liouville 和 Möbius 在任意 $`D\to\infty,\ D\le X`$ 时均得 $`o(1)`$。另给出 Bessel 剪切律、必要频窗和平方自由应用。证据为纸面证明和有限数值回放，未做 Lean 核验。一般固定移位双点 Elliott 及完整计数局部极限仍未解决。

**English abstract.** Fix a number field $`K`$ of degree $`n`$ and a bounded positive-volume Minkowski Lipschitz domain $`\mathcal B`$. In $`X^{1/n}\mathcal B`$, uniformly in the residue class with $`N\mathfrak a\le X^{1/4}`$ and in the shift, the two-point valuations at prime ideal norms up to $`X^{1/(10^5nU)}`$ have total variation distance $`O_{K,\mathcal B}(\ell^{-10})`$ from independent local pairs, where $`\ell=\log X,\ U=\log\ell`$. At shift one without congruence restrictions, arbitrary difference and joint atoms of the full counts are $`O(U^{-1/2})`$ and $`O(U^{-1})`$ at every sufficiently large scale. The truncated counts satisfy local limit laws. Under the non-pretentiousness condition below, the Gaussian short-box mean with additive supremum outside the spatial average is $`O_B(L^{-.91})`$ for $`\exp(L^{.99})\le D\le X`$. For Gaussian Liouville and Möbius this gives $`o(1)`$ whenever $`D\to\infty,\ D\le X`$. We also give a Bessel shear law, necessary frequency windows and squarefree applications. Evidence consists of paper proofs and finite numerical replay. No Lean verification was performed. General fixed-shift two-point Elliott and full-count local limit laws remain unresolved here.

## 主要结果 / Main results

以下均为[论文](paper/main.pdf)中的纸面论证。样本去掉 $`0,-\eta`$，按剩余点数归一化。每个素理想处的两端共用一个 Haar 样本，不同处独立。<br>
All entries refer to paper proofs in the [preprint](paper/main.pdf). Sample probabilities omit $`0,-\eta`$ and use the remaining count. The two endpoints share one Haar draw at each prime ideal, independently across ideals.

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
|---|---|---|
| 移动同余类 / Moving AP | $`\beta,\eta\in\mathcal O_K`$ 任意，保留全部赋值 / arbitrary, uncapped valuations at the selected primes | Thm 1.1, §2 |
| EPS 上界与截断局部极限 / Concentration and truncated LLT | $`\mathfrak a=(1),\eta=1`$，两端任选 / either endpoint may use $`\Omega_K,\omega_K`$, or in $`\mathbb Z[i]`$ also $`\Omega_{\mathbb Z}(Nz)`$ by representation. All $`a,b,m\in\mathbb Z`$. | Thm 1.2, §§3–4. 联合与差值局部误差 / joint and difference errors $`O(U^{-3/2}), O(U^{-1})`$ |
| 四符号与双平方自由 / Four signs and twin squarefreeness | 同一抽样 / same sample. 截断 / truncated $`\lambda_y`$ each pattern $`1/4+O(\ell^{-1})`$. 完整 / full squarefree pair $`\prod_{\mathfrak p}(1-2/P^2)+O(\ell^{-10})`$, $`P=N\mathfrak p`$ | Cor. 3.1 |
| 高斯短盒、极格 / Gaussian boxes and polar cells | 下列参数及距离，小弧无需距离 / parameters and distance below, no distance on minor arcs | Thm 1.3, Cor. 1.4, Prop. 9.1, Cor. 10.2 |
| Bessel 剪切 / Shear | 全盘 / full disk, $`1\le h=\lvert\eta\rvert\le\sqrt X`$, $`a=h\sqrt{m^2+4t^2}/\sqrt X`$, $`4\mid m`$. Profile $`2\int_0^1 rJ_0(a/r)\,dr`$ | Thm 6.1, Cor. 6.2. 频窗仅为必要条件 / necessary windows only |
| 小周期乘平方自由 / Periodic times squarefree | $`W_0=\min(\ell,\exp\mathcal D_X(\ell^{1/125},\ell,\ell;f))^{1/1000}`$, $`N\mathfrak a,N\mathfrak b\le W_0`$, all sectors and classes, $`0<\lvert\eta\rvert\le\sqrt X`$. 去平方自由条件时位移任意 / any shift without the squarefree indicator | Thm 7.1, $`O(W_0^{-1})`$ with disk normalization |
| 移位高斯素元 / Shifted Gaussian primes | $`0<\lvert\eta\rvert\le\sqrt X`$，每个缔合元分别计数 / all associates, weight $`\log N\varpi/(4X)`$ | Thm 7.3, $`\prod_{\mathfrak p\nmid(\eta)}(1-1/(P(P-1)))+O_{B_0}(\ell^{-B_0})`$, any fixed $`B_0>0`$ |

### 短盒定理的量词 / Short-box quantifiers

令 $`f`$ 为一有界积性函数，$`f(0)=0`$，剥去单位角色后的理想函数记为 $`f^\circ`$。$`B`$ 为固定面积一的有界 Lipschitz 域。下式先固定频率再平均中心。<br>
Let $`f`$ be 1-bounded and multiplicative, extended by $`f(0)=0`$, and let $`f^\circ`$ be its ideal function after removing the unit character. Let $`B`$ be a fixed bounded Lipschitz domain of area one. The frequency is fixed before averaging centers.

```math
\sup_{\gamma\in\mathbb C/\mathbb Z[i]}\frac1{\pi X}
\int_{\lvert v\rvert\le\sqrt X}\left\lvert \frac1D\sum_{z\in(v+\sqrt D B)\cap\mathbb Z[i]}f(z)e^{2\pi i\Re(\gamma z)}\right\rvert d^2v
\ll_B L^{-.91}.
```

取充分大的 / Take sufficiently large $`L\le\ell^{1/100000}`$, $`\exp(L^{.99})\le D\le X`$, $`M_*=2L^{30}\sqrt{X/D}+10\ell`$. 需要 / Require

```math
\mathcal D_X(L^4,M_*,M_*;f)=
\inf_{\chi,m,t}\sum_{P\le X}
\frac{1-\Re(f^\circ(\mathfrak p)\overline{\chi(\varpi)}e^{-im\arg\varpi}P^{-it})}{P}
\ge40\log L.
```

这里 $`(\varpi)=\mathfrak p`$，$`\chi`$ 遍历模范数至 $`L^4`$ 的有限乘法角色，非可逆类取零。$`m\in\mathbb Z,\ t\in\mathbb R`$，两者绝对值至多 $`M_*`$，所有单位满足 $`\chi(u)u^m=1`$。零相位只需模一。若对所有 $`1\le Nq\le L^4`$ 及高斯整数 $`a`$ 都有 $`\lvert \gamma-a/q\rvert>L^4/\sqrt D`$，则无需距离条件，界为 $`O_B(L^{-.97}\log L)`$，在 $`D\ge\exp(L^{.995})`$ 改为 $`O_B(L^{-.99}\log L)`$。

Here $`(\varpi)=\mathfrak p`$ and $`\chi`$ ranges over finite multiplicative characters of modulus norm at most $`L^4`$, extended by zero on nonunits. Both $`m\in\mathbb Z`$ and $`t\in\mathbb R`$ have absolute value at most $`M_*`$, with $`\chi(u)u^m=1`$ on all units. At zero phase only modulus one is needed. If $`\lvert \gamma-a/q\rvert>L^4/\sqrt D`$ for every Gaussian fraction with $`1\le Nq\le L^4`$, no distance assumption is needed. The bound is $`O_B(L^{-.97}\log L)`$, improving to $`O_B(L^{-.99}\log L)`$ for $`D\ge\exp(L^{.995})`$.

## 研究背景与证明方法 / Context and proof method

[数域 Mertens / Number-field Mertens](https://arxiv.org/abs/2007.10313) 提供素理想的倒数质量。先扣除模数强制的赋值，再对任意局部测试作有限差分。完整计数用分块 Bonferroni 筛和首次可用尺度的见证因子，保留目标事件的概率损失。[MR](https://doi.org/10.4007/annals.2016.183.3.6) 和 [MRT 定理 1.7](https://arxiv.org/pdf/1503.05121v3) 处理整数短区间。[Järviniemi–Teräväinen](https://arxiv.org/abs/2303.05822) 研究窄扇区几乎素数。这里同时缩小径向和角向宽度，用两种稀疏均方及多带素理想分解处理主弧，用余因子平移处理小弧。引用 [Kuś 预印本定理 1.1](https://arxiv.org/pdf/2605.19105v2)、[Mitsui 定理的 Kai 表述](https://arxiv.org/pdf/2209.11816) 和 [Coleman 无零区](https://doi.org/10.1112/S0025579300013000)。没有历史优先权声明。

The coupling combines prime ideal reciprocal mass with finite differences after removing forced valuations. The full-count argument combines block Bonferroni bounds with a witness for the first usable scale. MR and MRT Theorem 1.7 concern short intervals of integers. Järviniemi–Teräväinen study almost primes in narrow sectors. Here both polar widths shrink. Two sparse mean squares and several prime ideal ranges control major arcs, and translating the cofactor treats minor arcs. The analytic inputs above include Kuś's preprint Theorem 1.1, Mitsui's theorem as stated by Kai, and Coleman's zero-free region. No priority claim is made.

**边界 / Limits.** $`f(z)=e^{4i\arg z}`$ 表明任意积性函数减全盘均值的短盒均方不必趋零。§11 仍缺伸缩图的重复访问、删点和非回溯矩估计。<br>
The angular example rules out unrestricted mean-square comparison with the disk mean. Section 11 leaves repeated visits, pruning and nonbacktracking moments of the dilation graph open.

## 构建与核验 / Build and verification

在本子目录执行。将解释器路径换成本机等价版本即可。脚本只用标准库。  
Run from this directory. Equivalent local executable paths may be substituted. The script needs only the Python standard library.

```sh
set -eu
export PATH="/Users/disillusion/.local/bin:$PATH"
export TMPDIR="$PWD"
(
  cd paper
  latexmk -pdf -interaction=nonstopmode main.tex
  if grep -E '^!|undefined|Missing character|Overfull' main.log; then exit 1; fi
  latexmk -c main.tex
)
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py > scripts/replay.log
cmp scripts/verify.log scripts/replay.log
shasum -a 256 scripts/verify.py scripts/verify.log
rm scripts/replay.log
```

| 文件 / File | SHA-256 |
|---|---|
| [verify.py](scripts/verify.py) | `26d7a0f08b367a6bcbb4f340dcc878476052af96e8e0d760eb086259f73c3c20` |
| [verify.log](scripts/verify.log) | `1c5677a7a4f5878bc926dc0dd621628ff019f2ba50c96a60fb28d2da719c5e38` |

本地工作目录起初没有 LaTeX 辅助文件。使用 TeX Live 2026、pdfTeX 1.40.29、latexmk 4.88 多轮编译，最终退出码 0，24 页，无编译错误、未定义引用或 `??`。PDF 元数据和正文均核对。用 CPython 3.13.5 生成日志，再以独立进程回放，两个进程和 `cmp` 均退出 0。整数、分数和定点区间检验见论文 §12。径向、混合积分及若干谱值为浮点诊断，跨平台末位可能不同。未做独立检出、CI、Lean 编译或公理审计，不以回放证明渐近估计。

Local builds started without LaTeX auxiliary files and used TeX Live 2026, pdfTeX 1.40.29 and latexmk 4.88 over multiple passes. The final build exited 0 with 24 pages, zero errors, no undefined references and no `??`. PDF metadata and text were checked. Two independent CPython 3.13.5 processes produced identical logs. Both runs and `cmp` exited 0. Section 12 distinguishes integer, rational and fixed-point checks from floating-point radial, hybrid and spectral diagnostics. Last digits can vary across platforms. No independent checkout, CI, Lean build or axiom audit was performed. Numerical replay does not prove asymptotic estimates.

## 提交与贡献 / Contributions and milestones

时间为本地执行记录，非公开提交、合入或发布时间。项目原始高斯双点推导与有限检查来自 2026-12-12 的 Gaussian two-point Elliott 探索记录，本文重新推导并扩充二维短盒部分。  
Times refer to local execution only. The project's 2026-12-12 Gaussian two-point Elliott notes supplied the initial derivations and checks. This version develops the two-dimensional short-box argument. No public commit, merge or release is asserted.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
|---|---|---|
| 局部赋值与短盒实验、日志回放 / Local digits, short sums, replay | OurGoldbachProofs · [log](scripts/verify.log) | 2026-12-13 00:50 UTC+8 / 2026-12-12 16:50 UTC |
| 数域复核、二维短盒推导与编译 / Number-field audit, short-box derivation and build | OurGoldbachProofs · [source](paper/main.tex) · [notebook](MANUSCRIPT.md) | 2026-12-13 00:55 UTC+8 / 2026-12-12 16:55 UTC |
| 全文、元数据及交叉引用检查 / PDF text, metadata and references | OurGoldbachProofs · [PDF](paper/main.pdf) | 2026-12-13 00:56 UTC+8 / 2026-12-12 16:56 UTC |

## 论文、引用与许可证 / Paper, citation, and license

[论文 / Paper](paper/main.pdf) · [源码 / Source](paper/main.tex) · `\author{OurGoldbachProofs}`. OpenAI Codex 辅助推导、撰稿与数值核验。OpenAI Codex assisted with derivations, drafting and numerical checks.

建议引用 / Suggested citation

> OurGoldbachProofs. *Two-point Kubilius laws in number fields and short exponential sums over the Gaussian integers*. Preprint, December 2026. OurGoldbachProofs/anon-manuscript, 04-numberfield-kubilius-and-2d-mrt.

本目录沿用仓库 [Apache-2.0 许可证](../LICENSE)。本预印本未提供独立 DOI。  
This directory uses the repository's [Apache-2.0 license](../LICENSE). No separate preprint DOI is supplied.

