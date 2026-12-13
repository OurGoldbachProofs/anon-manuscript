# GL(2) 自守-乘性最优双点 Elliott 定理与联合 Sato–Tate × Erdős–Kac 局部极限定理 / Optimal GL(2) Automorphic–Multiplicative Two-Point Elliott Bounds and Joint Sato–Tate × Erdős–Kac Local Limit Theorems

固定任意级、任意特征、整权至少 2 的归一化全纯尖新形式 $`\phi`$。令 $`L=\log X,\ y=\log L`$，非 CM 时 $`a=8/(3\pi)`$，CM 时 $`a=2/\pi`$。固定 $`B\ge0,C\ge1,\eta>0`$，对所有整数 $`0<\lvert h\rvert\le X,\ 1\le\ell\le L^B`$、所有剩余类、区间 $`I\subset[1,X]`$ 和乘法权 $`\lvert g\rvert\le d_C`$，$`\lambda_\phi(n)g(n+h)`$ 在该区间与剩余类上的和为 $`O_{\phi,B,C,\eta}((X/\ell)L^{a-2+\eta})`$。在 $`h=-2,\ell=1`$ 时，1 有界权已给出相差 $`L^{o(1)}`$ 的匹配下界。固定零权 Maass 尖新形式的上界为 $`O_{\phi,B,C,\eta}(XL^{-1+\eta})`$。非 CM 全纯形式的素数角度与 $`\Omega(p+h)`$ 满足完整联合局部律，$`1\le h\le X`$ 中至多 $`O_\phi(Xy^{-1/3})`$ 个例外，误差 $`O_\phi(y^{-3/4})`$。每个固定非零位移的小素因子版本误差为 $`O_{\phi,h}(1/y)`$。固定移位锐度与一般特征的素数比较使用 Hughes 预印本定理 7。**证据为无条件纸面证明稿与确定性有限数值核验，未经同行评议，未作 Lean 形式化。**

Fix a normalized holomorphic cuspidal newform $`\phi`$ of integral weight at least two, of any level and nebentypus. Put $`L=\log X,\ y=\log L`$, with $`a=8/(3\pi)`$ for non-CM forms and $`a=2/\pi`$ for CM forms. For fixed $`B\ge0,C\ge1,\eta>0`$, all integers $`0<\lvert h\rvert\le X,\ 1\le\ell\le L^B`$, all residue classes, intervals $`I\subset[1,X]`$ and multiplicative $`\lvert g\rvert\le d_C`$, the sum of $`\lambda_\phi(n)g(n+h)`$ on that interval and class is $`O_{\phi,B,C,\eta}((X/\ell)L^{a-2+\eta})`$. At $`h=-2,\ell=1`$ a lower bound for 1-bounded weights matches up to $`L^{o(1)}`$. For a fixed weight-zero Maass cuspidal newform the upper bound is $`O_{\phi,B,C,\eta}(XL^{-1+\eta})`$. For non-CM holomorphic forms the prime angle and full $`\Omega(p+h)`$ satisfy a joint local law with error $`O_\phi(y^{-3/4})`$ outside $`O_\phi(Xy^{-1/3})`$ shifts among $`1\le h\le X`$. The small-prime version at each fixed nonzero shift has error $`O_{\phi,h}(1/y)`$. Fixed-shift sharpness and the general-character prime comparison use Theorem 7 of Hughes's preprint. **The evidence consists of an unconditional paper proof manuscript and deterministic finite numerical checks. It has not been peer-reviewed or formalized in Lean.**

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

一律省略非正算术自变量。乘法只要求互素时成立。权可随 $`X`$ 变化。 / Omit nonpositive arithmetic arguments. Weights may depend on $`X`$ and need only be multiplicative on coprime arguments.

```math
S(g)=\sum_{\substack{n\in I,\ n+h>0\\n\equiv b\bmod\ell}}\lambda_\phi(n)g(n+h),\quad
D_v(k)=\frac{\exp(-(k-v)^2/(2v))}{\sqrt{2\pi v}},\quad
\mathcal P_h(J,k;u)=\frac1X\sum_{\substack{p\le X,\ p\nmid N,\ p+h>0\\\theta_p\in J,\ u(p+h)=k}}\log p.
```

对每个特征值固定一个平方根。 / Fix one square root per character value. Then $`2\cos\theta_p=\lambda_\phi(p)/\zeta(\varepsilon(p))`$, $`\theta_p\in[0,\pi]`$, $`d\mu=(2/\pi)\sin^2t\,dt`$. Both C laws are simultaneous in every interval $`J\subset[0,\pi]`$ and $`k\in\mathbb Z`$ and also hold with $`1/\pi(X)`$ per prime. 两条 C 定理均同时适用于全部区间与整数层，也可改用普通素数计数除以 $`\pi(X)`$。

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| A · $`\lvert S(g)\rvert\ll (X/\ell)L^{a-2+\eta}`$ | 摘要全部参数，含非互素类 / All parameters above, including non-reduced classes, $`\gcd(b(b+h),\ell)`$ unrestricted | [纸面证明 / Proof §§2–5](paper/main.pdf#page=3) · [推导 / Notebook §§2–5](MANUSCRIPT.md) |
| A-Maass · $`\lvert S(g)\rvert\ll XL^{-1+\eta}`$ | 相同权、区间和同余范围，固定零权新形式 / Same weights, intervals and classes, fixed weight-zero newform, no $`1/\ell`$ gain | [Proof §§3–5](paper/main.pdf#page=6) |
| 锐度 / Sharpness · $`\sup_{\lvert g\rvert\le1}\lvert S(g)\rvert\gg_\phi XL^{a-2}/y^2`$ | 全纯，乘法权，$`I=[1,X],h=-2,\ell=1`$ / Holomorphic, multiplicative weights, fixed shift | [Proof §7](paper/main.pdf#page=10) · Hughes 7 |
| B-Comparison · $`\sum_{p\le X}(\log p)f(p+h)=\sum_{n\le X}\Lambda_W(n)f(n+h)+O_{\phi,h,\eta}(XL^{a/2-1+\eta})`$ | 固定 $`h\ne0`$，乘法 $`\lvert f\rvert\le\lvert\lambda_\phi\rvert`$ / Fixed shift, multiplicative majorized weights. $`W=L^{B_0}`$ with sufficiently large fixed $`B_0`$. For $`f=\lambda_\phi`$ the model saves every log power. | [Proof §6](paper/main.pdf#page=10) · Hughes 7 |
| C1 · $`\mathcal P_h(J,k;\Omega)=\mu(J)D_y(k)+O_\phi(y^{-3/4})`$ | 非 CM，$`\Omega=\sum_q v_q`$ 计重数 / Non-CM, counted with multiplicity. At most $`O_\phi(Xy^{-1/3})`$ exceptions in $`1\le h\le X`$ | [Proof §§8–9](paper/main.pdf#page=12) |
| C2 · $`\mathcal P_h(J,k;u_0)=\mu(J)D_{y/4}(k)+O_{\phi,h}(1/y)`$ | 非 CM，每个固定整数 $`h\ne0`$ / Non-CM, every fixed nonzero integer shift, $`u_0(n)=\sum_{q\le\exp(L^{1/4})}v_q(n)`$ | [Proof §10](paper/main.pdf#page=16) |
| 八项推论 / Eight corollaries | Möbius 与 Liouville、角色、加性统计、除数权、光滑与粗数、第二形式、素数符号质量、条件角度 / Möbius and Liouville, characters, additive layers, divisor weights, smooth and rough numbers, a second form, prime sign masses, conditional angles | [Proof §12](paper/main.pdf#page=18) · [源码 / Source](paper/main.tex) |
| 有限核验 / Finite checks | $`\Delta`$ 与 CM32 的系数至 50002 / Coefficients through 50002, 129960 Hecke pairs per form | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [Appendix](paper/main.pdf#page=19) |

$`\Lambda_W(n)=1_{(n,\prod_{p\le W}p)=1}\prod_{p\le W}(1-1/p)^{-1}`$。其中 $`B_0`$ 是充分大的固定常数。取 $`f=\lambda_\phi`$ 时，模型和对每个固定 $`A>0`$ 均为 $`O_{\phi,h,A}(XL^{-A})`$。最优性只针对全纯统一界的对数幂。逐个固定 $`h`$ 的完整联合局部律仍未由本文证明。 / Optimality refers to the uniform holomorphic logarithmic exponent. A full joint local law for each prescribed shift remains unproved here.

## 研究背景与证明方法 / Context and proof method

- [Jiang–Lü, IMRN 2024](https://doi.org/10.1093/imrn/rnad059) 的[预印本定理 1.1](https://arxiv.org/abs/2204.08215) 对满级全纯或 Maass 形式和 $`0<\lvert h\rvert\ll X`$ 给 $`Xy^{(\gamma+1)/2}/L`$。假设总二矩 $`\ll XL^c`$，避开 $`[L^{16(c+2)},X^\delta]`$ 素因子的二矩 $`\ll Xy^\gamma/L`$，$`0<\delta<1/22`$。 / The level-one holomorphic or Maass benchmark for $`\sum f(n)\lambda(n+h)`$ uses the full and sifted second-moment bounds above. 定理 A 在任意固定级保留等差类密度，并省去 $`2-a-\eta`$ 次对数。 / Theorem A retains progression density at arbitrary level and saves $`2-a-\eta`$ log powers.
- [Harcos 2001 / 2003](https://arxiv.org/abs/math/0101096) 与 [2023 勘误](https://www.renyi.hu/~gharcos/additive_erratum.pdf) 给出的代价为 $`(ab)^{+1/10}`$。标记 $`n+h`$ 的中等素因子，平方后得 $`p'u-pv=(p-p')h\ne0`$。未标记集在同余类上同时筛两条线性式。 / The corrected dilation cost applies after comparing distinct primes at a common cofactor. The positive sieve keeps the factor $`\gcd(r,\ell)`$ and omits primes dividing $`rh`$. The Maass argument instead sieves the Rankin–Selberg second moment.
- [Assing–Blomer–Li 2020 / 2021, Thm. 1.3](https://arxiv.org/abs/2005.13915) 对其平凡特征范围有移动位移幂次节约，取共同上端 $`2X`$ 后覆盖 $`0<\lvert h\rvert\le X`$。 / Their power saving already treats the signed prime problem in that setting. It does not insert an arbitrary weight at the same point as the Hecke coefficient.
- [Hughes 2612.15815v1](https://arxiv.org/abs/2612.15815v1) 定理 5 在 $`C=2`$ 时没有对数节约。定理 7 利用绝对特征值的素数倒数和给出 B 和固定移位下界。 / Theorem 5 gives no log saving at $`C=2`$. Theorem 7 uses the two-ended prime harmonic bound for $`F=\lvert \lambda_\phi\rvert`$. Corollary 11 displays a local formula at shift 2 without angle restrictions. [Walsh 2610.40439v2](https://arxiv.org/abs/2610.40439v2) 定理 1.1 处理移位除数乘积，第 1.2.4 节展望平方 Hecke 系数。 / Walsh proves a divisor-product result and discusses squared Hecke coefficients as future work.
- C1 用移位均方、Selberg–Delange 中心化和角度夹逼。C2 用截断卷积与 Bombieri–Vinogradov。 / C1 combines Parseval, centering and angular approximation. C2 uses a truncated divisor expansion and averaged distribution in progressions. The [fixed-shift obstruction](paper/main.pdf#page=17) is the coupled coefficient $`A((pr-h)/d)`$ in a Vaughan Type I sum.

检索截止 **2026-12-13**，范围为上述 arXiv 版本、相关题名与主题检索、作者勘误、期刊与 DOI 记录。未作首创性声明。 / Comparison cutoff **2026-12-13**. Coverage includes the cited arXiv versions, targeted title and subject searches, author corrections and journal or DOI records. No historical priority claim is made.


## 构建与核验 / Build and verification

从本目录运行。环境为 TeX Live 2026、pdfTeX 1.40.29、latexmk 4.88、CPython 3.13.5。 / Run in this directory. Python uses only the standard library. The commands below reproduce the local build and comparison.

```sh
(
  cd paper || exit 1
  export PATH="/Users/disillusion/.local/bin:$PATH"
  export TMPDIR="$PWD" TEXMFVAR="$PWD/.texmf-var" TEXMFCONFIG="$PWD/.texmf-config"
  /Users/disillusion/.local/bin/latexmk -pdf -interaction=nonstopmode main.tex
)
set -o pipefail
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成日志的命令如下。复核现有记录时只运行上面的比对，以保留基准。 / The initial log was generated with the following command. Use the comparison above to check the existing baseline.

```sh
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`f22cd593a8eb8e4cbcc3b23a4dde57b24129cafb24bd60c96ecdbed626239ac8`

- **本地结果 / Local results**　从源码构建 20 页，最终日志无 LaTeX 错误、未定义引用或溢出框。独立进程重算，`cmp` 退出码 0。 / Built 20 pages from source, with zero LaTeX errors, undefined references or overfull boxes in the final log. A separate process recomputed the data and `cmp` exited 0. These are local results without a CI or independent-checkout claim.
- **数值范围 / Numerical scope**　整数运算核验两套 $`\Delta`$ 展开、CM32 素数系数、Hecke 关系与包络，还检查移位双射、非互素周期和截断卷积。显示值用 55 位 Decimal。 / Integer checks cover two expansions for $`\Delta`$, CM32 prime coefficients, Hecke relations and envelopes, plus the shifted bijection, non-unit progression periods and truncated convolution. Displayed sums use 55-digit Decimal arithmetic. Finite examples cannot certify asymptotic exponents.
- **证明边界 / Proof boundary**　外部定理见[手稿第 12 节](MANUSCRIPT.md)与[参考文献](paper/main.pdf#page=19)。本文给出标记、二维筛、插值、模型下界、零次数中心化和截断推导。A 的上界与 C1、C2 不需要 Hughes。 / The paper proves the reductions, sieve estimates, interpolation, model lower bound, centering and truncation using the listed analytic inputs. The upper bounds and both local laws are independent of Hughes.
- **形式化状态 / Formal status**　可先形式化有限恒等式、CRT 和参数核算。自守卷积、Rankin–Selberg、对称幂素数定理、筛法、Hughes 7 与局部律的解析输入仍需形式化接口。 / Finite identities and exponent arithmetic are possible starting points. The deep analytic inputs would need separate formal interfaces. No Lean 4 build or axiom audit was performed.

## 提交与贡献 / Contributions and milestones

以下为本地文件和执行记录的时间，不代表 Git 提交或公开发布。 / The times refer to local work and verification, with no commit or public release implied.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 确定性核验与回放 / Deterministic replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 00:35 UTC+8 / 2026-12-12 16:35 UTC · `cmp` 通过 / passed |
| 英文证明与编译 / Manuscript and compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 00:51 UTC+8 / 2026-12-12 16:51 UTC · 20 页 / pages |
| 纸笔推导及输入审查 / Derivation and source audit | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) | 2026-12-13 00:59 UTC+8 / 2026-12-12 16:59 UTC · 手稿整理 / notebook prepared |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、核对及编写脚本。引用下列手稿版本时请保留预印本依赖与未评议状态。 / AI assisted with drafting, checking and coding. This citation identifies the unreviewed manuscript version with the preprint dependencies described above.

```bibtex
@unpublished{OurGoldbachProofs2026GL2,
  author = {{OurGoldbachProofs}},
  title  = {Optimal {GL(2)} Automorphic--Multiplicative Two-Point
            Elliott Bounds and Joint Sato--Tate and Erd{\H o}s--Kac Local Laws},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/01-gl2-automorphic-elliott}
}
```
