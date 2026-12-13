# 固定位移下的 Rankin–Selberg 平方权与乘性函数 / Fixed shifts of Rankin–Selberg square weights and multiplicative functions

固定任意级、任意中心特征、整权至少 2 的归一化非 CM 全纯尖新形式 $`\phi`$ 和非零整数 $`h`$。对平移 $`h`$ 的乘性测试，把 $`F_\phi(n)=\lvert \lambda_\phi(n)\rvert^2`$ 换成小素因子模型。对模至多 1 或由另一全纯新形式的平方权控制的测试，误差为 $`O(X(\log X)^{-\delta+\eta})`$，其中 $`\delta=(1-3\sqrt3/(2\pi))/50`$，$`\eta>0`$ 任意。由此得到两个非 CM 平方权的固定移位主项，以及以 $`F_\phi(n)`$ 加权的 $`\Omega(n+h)`$ 局部高斯律。**证据为依赖 Hughes v1 等文献的无条件纸面证明稿和确定性有限核验。未经同行评议，未作 Lean 形式化。**

Fix a normalized non-CM holomorphic cuspidal newform $`\phi`$ of integral weight at least two, of arbitrary level and nebentypus, and a nonzero integer $`h`$. Against a multiplicative test shifted by $`h`$, we replace $`F_\phi(n)=\lvert \lambda_\phi(n)\rvert^2`$ by a small-prime model. For tests bounded by one or by the square weight of another holomorphic newform the error is $`O(X(\log X)^{-\delta+\eta})`$ for every $`\eta>0`$, where $`\delta=(1-3\sqrt3/(2\pi))/50`$. This gives a fixed-shift main term for two non-CM square weights and a local Gaussian law for $`\Omega(n+h)`$ weighted by $`F_\phi(n)`$. **The evidence is an unconditional paper proof manuscript using Hughes v1 and other cited inputs, with deterministic finite checks. It has not been peer-reviewed or formalized in Lean.**

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

令 $`L=\log X,\ y=\log L,\ a=3\sqrt3/(2\pi),\ \delta=(1-a)/50=0.00346013\ldots`$。$`F=F_\phi`$，$`G=F_\psi`$，$`A`$ 是 $`\mathrm{Ad}\phi`$ 的标准系数。省略非正自变量。$`g`$ 只需对互素整数乘性，可随 $`X`$ 变化。除注明外，$`h\ne0`$ 固定。 / Write $`F=F_\phi`$, $`G=F_\psi`$ and let $`A`$ denote the standard adjoint coefficients of $`\phi`$. Omit nonpositive arguments. The test $`g`$ may depend on $`X`$ and need only be multiplicative on coprime arguments. The shift $`h\ne0`$ is fixed unless specified.

```math
 s_u(n)=\prod_{p\le u}p^{v_p(n)},\quad
 c_F=\operatorname{Res}_{s=1}\sum_{n\ge1} F(n)n^{-s},\quad
 D_p(F)=(1-1/p)\sum_{j\ge0}F(p^j)p^{-j}.
```

```math
 w=L^{B_0},\quad M_{F,w}(n)=\frac{c_F F(s_w(n))}{\prod_{p\le w} D_p(F)},\qquad
 J_p(h)=\int_{\mathbb Z_p}F(p^{v_p(t)})G(p^{v_p(t+h)})\,dt .
```

$`B_0`$ 取充分大的固定常数，$`dt`$ 为概率 Haar 测度。$`d_C`$ 是 $`\zeta(s)^C`$ 的系数，$`\Omega`$ 计重数。 / Take any sufficiently large fixed $`B_0`$ and probability Haar measure $`dt`$. The coefficients of $`\zeta(s)^C`$ are $`d_C`$, and $`\Omega`$ counts primes with multiplicity.

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| $`\sum_{n\le X}(F(n)-M_{F,w}(n))g(n+h)\ll XL^{\rho-1-\delta+\eta}`$ | $`\phi`$ 非 CM / non-CM. For $`\lvert g\rvert\le1,G,G(s_w(\cdot))`$ take $`\rho=1`$，$`\psi`$ 可含 CM / CM allowed for $`\psi`$. For $`\lvert g\rvert\le d_C`$ take $`\rho=C\ge1`$. | [定理 / Theorem 4.1](paper/main.pdf#page=14) · [引理 / Lemma 3.1](paper/main.pdf#page=5) |
| $`\sum_{n\le X}F(n)G(n+h)=Xc_Fc_G\prod_p J_p(h)/(D_p(F)D_p(G))+O(XL^{-\delta+\eta})`$ | 两形式均非 CM，允许相同，局部因子可为零 / Both non-CM, possibly identical, local zeros allowed | [定理 / Theorem 5.1](paper/main.pdf#page=18) |
| $`\sum_{n\le X,\ \Omega(n+h)=k}F(n)=c_F X e^{-(k-y)^2/(2y)}/\sqrt{2\pi y}+o(X/\sqrt y)`$ | 非 CM，对所有整数 $`k`$ 一致的绝对误差 / Non-CM, uniform absolute error for all $`k\in\mathbb Z`$ | [定理 / Theorem 5.3](paper/main.pdf#page=19) |
| $`\sum_{n\le X}F(n)g(n+h)\ll XL^{-1/2+\eta}`$ | $`g=\mu`$ 或 / or $`(-1)^\Omega`$，含 CM / CM allowed. 非 CM 时用 $`A`$ 代 $`F`$ 得 / For non-CM, replacing $`F`$ by $`A`$ gives $`XL^{a/2-1+\eta}`$. | [推论 / Corollary 5.2](paper/main.pdf#page=18) · Hughes 1, 7 |
| $`\lvert\sum_{n\in I,\ n\equiv b\bmod\ell}A(n)g(n+h)\rvert\ll(X/\ell)L^{a-1+\eta}`$ | 非 CM，任意 / Non-CM, arbitrary $`\lvert g\rvert\le1`$, $`I\subset[1,X]`$ 区间 / interval, $`0<\lvert h\rvert\le X,\ \ell\le L^B`$, fixed $`B\ge0`$, 任意类 / all classes | [命题 / Proposition 6.2](paper/main.pdf#page=22) |
| 满级一般三阶 / Full-level general GL(3) · $`\sum_{\lvert h\rvert\le X}\lvert S_h\rvert^2\ll X^{5/2+\epsilon}L^{O_C(1)}`$ | 上行和中改用 / Replace $`A(n)`$ above by $`A_\Pi(1,n)`$ in Miller's setting, $`\lvert g\rvert\le d_C`$. 固定同一组 / Use common $`I,b,\ell,g`$ for all shifts. | [式 / Eq. (6.1)](paper/main.pdf#page=23) |
| 反例 / Counterexamples | 级 27 的 CM 模型与含升举的自旋相消 / Level-27 CM model and spin cancellation including lifts | [模 3 / Modulo 3](paper/main.pdf#page=21) · [Saito–Kurokawa](paper/main.pdf#page=24) |

对一般 $`d_C`$，相对 $`XL^{C-1}`$ 节约，$`C<1+\delta`$ 时得到绝对 $`o(X)`$。一般满级三阶的均方界给出除 $`O(X^{1-2\epsilon})`$ 个移位外的 $`O(X^{3/4+2\epsilon})`$，其中 $`\epsilon>0`$ 为小常数，例外集依赖测试权。 / For general $`d_C`$ the saving is relative to $`XL^{C-1}`$, giving $`o(X)`$ when $`C<1+\delta`$. The full-level degree-three mean square gives $`O(X^{3/4+2\epsilon})`$ outside $`O(X^{1-2\epsilon})`$ shifts for small fixed $`\epsilon>0`$. The exceptional set can depend on the test.

## 研究背景与证明方法 / Context and proof method

- [Walsh v2 §1.2.4](https://arxiv.org/abs/2610.40439v2) 在移位除数函数定理后讨论两个全纯 Hecke 平方的推广。[Kim 定理 1.1](https://arxiv.org/abs/2011.06142) 对同一满级形式、$`X^{2/3+\epsilon}\le H\le X^{1-\epsilon}`$，在 $`[X,2X]`$ 上除 $`O(HL^{-3A})`$ 个移位外给 $`O(XL^{-A})`$ 误差。本文处理逐个固定非零位移，实系数时与 Walsh 提问中的非 CM 新形式情形重合。 / Walsh discusses extension from divisors to two holomorphic Hecke squares. Kim obtains the displayed stronger error outside the stated exceptional set for the same full-level form. Here the shift is prescribed. The real-coefficient case covers the non-CM newform instance of Walsh's question.
- [Hughes v1](https://arxiv.org/abs/2612.15815v1) 定理 28 要求两长度至少 $`x^{1/6}`$ 和特定 Möbius 系数。本文用其定理 24、引理 25–27、31、35 与第 8 节恒等式，把引理 32–34 的尺度估计重做到 $`M,N\ge\frac12\exp((\log x)^{.98})`$。降筛点用引理 21 的大筛证明。 / Hughes's Theorem 28 requires both lengths at least $`x^{1/6}`$ and a specific Möbius coefficient. We use Theorem 24, Lemmas 25–27, 31, 35 and the identities in §8, reworking the estimates of Lemmas 32–34 for the displayed shorter lengths. Descent uses the large-sieve argument of Lemma 21.
- [Thorner](https://arxiv.org/abs/2404.06482v2) 的伴随素数定理处理低频，[Khale](https://arxiv.org/abs/2210.06457v1) 的 Dirichlet 零点自由区处理高频。[Ford](https://arxiv.org/abs/1910.08209) 的显式界使稀疏频率估计一致。正权估计采用 [Henriot 勘误](https://doi.org/10.1017/S0305004114000280)。 / Low frequencies use Thorner's adjoint prime theorem, high frequencies use Khale's Dirichlet zero-free region, and Ford's explicit bound gives uniformity on sparse frequencies. The positive-weight estimate uses Henriot's corrected Theorem 5.
- [Miller](https://arxiv.org/abs/math/0404521) 给三阶加性扭曲界。[Leung–Young](https://arxiv.org/abs/2511.19303) 处理固定矩阵差，不能直接推出整数两斜率界。一般三阶的逐移位相消、非升举自旋与五次标准序列仍未在本文解决。 / Miller bounds degree-three additive twists. Leung–Young treat a fixed matrix difference and supply no direct two-slope integer estimate. The general degree-three fixed-shift question, nonlift spin coefficients and degree-five standard coefficients remain outside the results.

文献比对截至 2026-12-13，限于所列 arXiv 版本、期刊勘误、LMFDB 记录和[配套论文 01](../01-gl2-automorphic-elliott/paper/main.tex)。不主张历史优先权。 / Comparison cutoff 2026-12-13, covering the cited arXiv versions, journal erratum, LMFDB record and companion paper 01. No priority claim is made.

## 构建与核验 / Build and verification

从本目录运行，需先具备 TeX Live 2026、pdfTeX 1.40.29、latexmk 4.88 和 CPython 3.13.5。脚本仅使用标准库。 / Run from this directory with the listed local toolchain or equivalent paths. The verification script uses only the Python standard library.

~~~sh
set -eo pipefail
(
  cd paper
  export PATH="/Users/disillusion/.local/bin:$PATH"
  export TMPDIR="$PWD" TEXMFVAR="$PWD/.texmf-var" TEXMFCONFIG="$PWD/.texmf-config"
  /Users/disillusion/.local/bin/latexmk -pdf -interaction=nonstopmode main.tex
  /Users/disillusion/.local/bin/latexmk -c main.tex
)
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp scripts/verify.log -
shasum -a 256 scripts/verify.log
/Users/disillusion/miniconda3/bin/python3 -B ../scripts/check_standard.py
~~~

**scripts/verify.log SHA-256**

~~~text
3589628ce53bc82f8e3cb3451904e0ec3bc70b765cd428b38910b3e2dad44339
~~~

- **本地构建 / Local build**　从源码编译 27 页，最终日志零错误、零未定义引用、零溢出框。首次用上述 Python 命令重定向到 scripts/verify.log，另起进程完整重算并用 cmp 比对，退出码 0。 / Built 27 pages from source with zero errors, unresolved references or overfull boxes in the final log. The first run wrote scripts/verify.log. A fresh process recomputed the output without a result cache and cmp exited 0.
- **有限核验 / Finite checks**　对 $`\Delta`$ 的平方修正卷积逐项验至 50000。省略修正会错 19599 项，首错在 4。另查 CM 支撑至 600、8000 组 CRT 计数、30000 组完整 $`q`$ 部分解。实数示例以 52 位 Decimal 计算。 / The corrected convolution for $`\Delta`$ agrees through 50000. Omitting the correction yields 19599 mismatches starting at 4. Additional checks cover CM support through 600, 8000 CRT counts and 30000 full $`q`$-part decompositions. The numerical examples use 52-digit Decimal arithmetic.
- **复核重点 / Proof review**　[中文手稿第三、四节](MANUSCRIPT.md)与[论文第五页起](paper/main.pdf#page=5)列出路径计数、Gram 矩阵、频率切换和双截断。有限计算不认证解析估计或求积误差。未运行 Lean 4、公理审计或独立 CI。 / Review the path count, Gram matrix, frequency split and double truncation in §§3–4. Finite computations certify neither the analytic estimates nor a quadrature error enclosure. No Lean 4 build, axiom audit or independent CI run is claimed.

## 提交与贡献 / Contributions and milestones

以下为本地文件生成事件，时间为新加坡时间。未创建 Git 提交或发布版本。 / The entries record local file generation in Singapore time. No Git commit or release was created.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 整数与数值核验 / Integer and numerical checks | OurGoldbachProofs · [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) | 2026-12-13 01:48 UTC+8 · 生成日志 / Log generated |
| 纸笔推导与依赖核对 / Derivation and dependency audit | OurGoldbachProofs · [手稿 / Notebook](MANUSCRIPT.md) | 2026-12-13 02:11 UTC+8 · 完成手稿 / Notebook completed |
| 英文论文与编译 / English paper and build | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 02:12 UTC+8 · 生成 27 页 / 27 pages built |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Repository standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、审查和编写脚本。引用时请保留预印本依赖和未评议状态。 / AI assisted with drafting, review and implementation. The citation identifies an unreviewed manuscript with the preprint dependencies described above.

~~~bibtex
@unpublished{OurGoldbachProofs2026RankinSelberg,
  author = {{OurGoldbachProofs}},
  title  = {Fixed shifts of {Rankin--Selberg} square weights and multiplicative functions},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/06-rankin-selberg-square-elliott}
}
~~~

