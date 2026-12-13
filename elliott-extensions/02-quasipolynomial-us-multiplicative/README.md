# 任意一有界乘性函数的拟多项式高阶一致性与显式伪装减模 / Quasipolynomial Higher-Order Uniformity and Explicit Pretentious Model Subtraction for General 1-Bounded Multiplicative Functions

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [独立中文手稿 / Derivation notebook](MANUSCRIPT.md) · [有限核验 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log)

对每个固定整数 $`s\ge2`$ 和任意可随 $`X`$ 变化、仅要求互素乘性的复函数 $`\lvert f\rvert\le1`$，本文无条件推出全区间 $`\lVert f\rVert_{U^s[X]}\ll_s\exp(-c_s m_0^{1/E_s})`$，其中 $`m_0`$ 是下述平方距离，$`E_2=1`$。拟多项式逆命题保留原线性组合。显式光滑部与粗部模型使余项满足同一界，其中 $`m_0`$ 换成 $`L=\log\log X`$。七个推论包括对每个固定 $`k\ge2`$、首项与公差自由平均的联合局部极限，缩放后绝对误差为 $`O_k(L^{-1/3})`$。时间上限为 $`X^2`$ 时，$`s\ge3`$、固定 $`C>0`$、$`H\le CX^{1-2/s}`$ 有同一函数在所有窗口上反驳衰减。证据为引用公开定理的纸面证明与有限确定性重放，未经独立同行评审或 Lean 4 核验。

For each fixed integer $`s\ge2`$ and every complex $`\lvert f\rvert\le1`$ multiplicative on coprime inputs, possibly depending on $`X`$, we obtain the unconditional full-interval bound $`\lVert f\rVert_{U^s[X]}\ll_s\exp(-c_s m_0^{1/E_s})`$ for the squared distance below, with $`E_2=1`$. A quasipolynomial inverse reduction preserves the original linear combination. Subtracting an explicit smooth and rough model gives the same estimate with $`L=\log\log X`$ in place of $`m_0`$. Seven corollaries include a joint local limit law for each fixed $`k\ge2`$ with free initial point and difference and scaled absolute error $`O_k(L^{-1/3})`$. With a time cap of $`X^2`$, for $`s\ge3`$, fixed $`C>0`$ and $`H\le CX^{1-2/s}`$, one function defeats decay on every window. Evidence consists of paper proofs using cited results and deterministic finite replay. There is no independent peer review or Lean 4 verification.

## 主要结果 / Main results

$`X\ge16`$ 为整数，允许所有角色，包括诱导角色与模一角色。 / Take integral $`X\ge16`$ and all characters, including induced characters and the character modulo one.

```math
m_T(f;X)=\min_{\substack{q\le(\log(2X^2))^{1/125},\ \chi\bmod q\\ \lvert t\rvert\le T}}
\sum_{p\le X/2}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p},
\qquad m_0=m_{\log X},\qquad m=m_{X^2}\le m_0.
```

$`\Delta_X`$ is the maximal absolute AP sum divided by $`X`$. $`\mathcal C_X`$ also permits a 1-bounded polynomial nilsequence test of degree $`\le s-1`$, dimension $`\le D`$, complexity and Lipschitz norm $`\le M`$, with $`D,M\ge2`$. 两种和均按环境长度 $`X`$ 归一。区间范数计入有向和退化立方体。

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| A · 全区间 / Full interval | 范数界见摘要。另有 $`\mathcal C_X(f)\ll_s\min(1,M e^{-c_sm_0/D^{b_s}})`$。Both bounds also hold with $`m`$. | [纸面证明 / Proof §§2–4](paper/main.pdf#page=10) |
| B · 逆命题 / Inverse reduction | $`a=\sum c_i f_i`$，$`\sum\lvert c_i\rvert\le1`$。Correlation $`\ge\rho X`$ implies $`\min(L,\log(1/\Delta_X(a)))\le C_sD^{b_s}\log(2M/\rho)`$. | [原组合 / Original sum, §3](paper/main.pdf#page=6) |
| C · 减模 / Model subtraction | $`Y=(\log X)^{10^{-6}}`$，$`\Delta_X(f-f_{\rm pret})\ll Y^{-1}`$。Both A bounds apply to the error with $`L`$ replacing $`m_0`$. | [构造与证明 / Construction and proof, §5](paper/main.pdf#page=12) |
| D · 短窗 / Short windows | $`X\le x\le2X`$。一阶几乎处处，近全长高阶逐窗。Almost-all means and higher-order bounds near full length. For the counterexample in the abstracts, $`f_X(n)=n^{2iX^2}`$ has $`m\ge L/3-O(1)`$ and every local norm is $`\gg_{s,C}1`$. | [定量范围 / Exact ranges, §§1, 6](paper/main.pdf#page=15) |
| 1–2 · 幂零旋转、移动 AP / Nilrotations and moving APs | Fixed observables, arbitrary orbits. 索引长度 $`K`$ 的 nil 界付出 $`X/K`$ 因子。 | [证明 / Proofs, §7](paper/main.pdf#page=17) |
| 3–5 · 有权 AP、同时减模、素因子数模类 / Weighted APs, simultaneous substitution and residues | $`x,d`$ independent uniform on $`[N]`$, $`X=kN`$, $`n_j=x+jd`$ for $`0\le j<k`$. 固定模数 $`b`$ 时 $`\Omega`$ 或 $`\omega`$ 的联合模类主项为 $`b^{-k}`$。 | [证明 / Proofs, §7](paper/main.pdf#page=18) |
| 6 · 联合局部极限 / Joint local law | 同一自由公差取样。Uniform in $`\mathbf a\in\mathbb Z^k`$, with absolute error after scaling as in (7) below. | [反演 / Inversion, §8](paper/main.pdf#page=19) |
| 7 · 水平集和积 / Level sets and products | 完全乘性单位根值函数。The values at $`x,d`$ determine the extra product value at $`xd`$. | [证明 / Proof, §8](paper/main.pdf#page=21) |

```math
L^{k/2}\Pr(\Omega(n_j)=a_j\ \forall j)
=(2\pi)^{-k/2}\exp\left(-\sum_{j<k}(a_j-L)^2/(2L)\right)+O_k(L^{-1/3}).\tag{7}
```

这里没有固定公差或尾部相对误差的结论，也未给出修订时间上限后一般幂长窗的定量率。 / The law averages over the difference and gives no relative tail error. A general quantitative power-window estimate with an adjusted time search remains open in this argument.

## 研究背景与证明方法 / Context and proof method

[Frantzikinakis–Host](https://arxiv.org/abs/1403.0945) 已给出一般乘性函数的结构分解。[MRTTZ](https://arxiv.org/abs/2007.15644) 在幂长窗的定性逆结论中使用随窗长变化的时间尺度。[MRSTT II](https://arxiv.org/abs/2411.05770)、[Tao–Teräväinen](https://arxiv.org/abs/2107.02158) 以及 [MPPTW](https://arxiv.org/abs/2610.09567) 的算术权、减模方式与窗长条件见[对照表](paper/main.pdf#page=4)。这里保留维数依赖，同时允许 $`f`$ 随尺度改变。

The argument combines [Leng–Sah–Sawhney, Theorem 1.2](https://arxiv.org/pdf/2402.17994), [Teräväinen v2, Lemmas 3.9–3.10 and Proposition 5.2](https://arxiv.org/pdf/2610.03707v2), and [Leng, Theorem 4](https://arxiv.org/pdf/2312.10772). An adaptive Ramaré band produces a Type II convolution from one component. Its geometric conclusion acts on the original combination. The abelian branch reads mixed coefficients of a four-variable phase. [Granville–Harper–Soundararajan, Theorem 1.5](https://arxiv.org/pdf/1706.03749) calibrates the rough mean after a prime-power convolution correction.

模型为零或 $`f_{\rm pret}(dk)=f(d)B\chi_0(k)k^{i\tau}`$，其中 $`d`$ 只含不超过 $`4Y`$ 的素因子，$`k`$ 不含这些素因子。$`B`$ 是去扭转后的粗数均值，$`\lvert\tau\rvert\le2Y^{10}`$。推论 6 在大频率用有权 AP 界，在小频率用逐素数共享剩余对的 CRT 矩比较。零号槽的实际支撑为 $`[N]`$，须在该区间用移动 AP 结论。

**检索边界 / Search scope.** 截至 2026-12-12 UTC，核对表列 arXiv 论文，并用一般乘性函数、定量 Gowers 一致性、幂零序列与联合局部极限等关键词作定向网页检索。另对照 [He–Wang](https://arxiv.org/abs/2110.11699)、[Matthiesen](https://arxiv.org/abs/1405.1018) 和[相邻两项的局部极限](https://arxiv.org/abs/2610.28328)。The December 2026 comparison covers these arXiv texts and targeted web searches through December 12 UTC. Coverage is incomplete. No priority claim is made.

## 构建与核验 / Build and verification

在本子目录运行。 / Run from this directory. Tested with TeX Live 2026, pdfTeX 1.40.29, latexmk 4.88 and CPython 3.13.5. The script needs only the standard library and assertions enabled.

~~~sh
set -o pipefail
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
(cd paper && latexmk -c main.tex)
~~~

- [论文](paper/main.pdf) 从源码编译为 23 页，最终日志无 LaTeX 错误、未定义引用或引文，PDF 文本无 `??`。 / Local source build exited 0. The final PDF and log were checked for unresolved references.
- [脚本](scripts/verify.py) 生成[日志](scripts/verify.log) 后独立重跑，`cmp` 返回 0。 / The second run matched the saved bytes exactly. Log SHA-256 is `34c613ddadbdf07a7a1c6798aadc63481787bb6b7bc1048a3fa38459b1be4443`.
- 核验含二进制预算样例、平移四角、普通乘性卷积、CRT 矩、避带计数与二三阶立方体。 / These are finite identity checks. Decimal columns are illustrative. The sample powers $`1/26,1/48`$ do not certify inverse-theorem exponents.
- 解析输入还包括 [Halász 均值界](https://doi.org/10.4153/CJM-2003-047-0)、[MR II 定理 1.7](https://arxiv.org/pdf/2007.04290)、[Ford 界的表述](https://arxiv.org/pdf/2210.06457) 与经典有效素数定理。 / Constants are effective in terms of the quantitative inputs, with unspecified exponents left symbolic. The phase estimate retains the possible exceptional zero and uses the quadratic class number formula.
- **Lean 4** 尚未形式化，未运行 Lean 构建或公理审计。有限拆分与 CRT 可单独推进，几何降阶与慢变定理仍须形式化。 / No Lean build, axiom audit, public CI or independent checkout is claimed. See [the input and readiness inventory](MANUSCRIPT.md).

## 提交与贡献 / Contributions and milestones

时间为本地文件修改时间，精确到分钟。 / These are local artifact timestamps to the minute. They do not record a public push, merge or CI event.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 上游纸面推导 / Source derivation | OurGoldbachProofs · Goldbach FactGraph, `2026-12-12-tool3-quantitative-us-nilsequence-multiplicative/SUMMARY.md` | 2026-12-13 00:19 UTC+8 / 2026-12-12 16:19 UTC |
| 扩充有限检查 / Extended finite checks | OurGoldbachProofs · [Script](scripts/verify.py) and [log](scripts/verify.log) | 2026-12-13 00:36 UTC+8 / 2026-12-12 16:36 UTC |
| 审计、补证与预印本 / Proof audit and preprint | OurGoldbachProofs · [Source](paper/main.tex) and [PDF](paper/main.pdf) | 2026-12-13 00:49 UTC+8 / 2026-12-12 16:49 UTC |

## 论文、引用与许可证 / Paper, citation, and license

论文署名 / Paper author · `\author{OurGoldbachProofs}` · December 2026 · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

**推荐引用 / Suggested citation**

> OurGoldbachProofs. *Quasipolynomial Higher-Order Uniformity and Explicit Pretentious Model Subtraction for General 1-Bounded Multiplicative Functions*. December 2026. Research preprint, `anon-manuscript/02-quasipolynomial-us-multiplicative`.

本目录沿用仓库的 [Apache-2.0 许可证](../../LICENSE)。 / This directory follows the repository’s [Apache-2.0 license](../../LICENSE). Third-party publications retain their own rights. No release tag or DOI is asserted.

