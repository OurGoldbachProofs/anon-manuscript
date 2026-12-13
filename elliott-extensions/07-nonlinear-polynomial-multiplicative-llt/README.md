# 多项式位移中的乘性函数与联合 Erdős–Kac 局部极限 / Multiplicative functions on polynomial progressions and a uniform joint Erdős–Kac local law

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔推理手稿 / Derivation notebook](MANUSCRIPT.md) · [确定性脚本 / Script](scripts/verify.py) · [完整输出 / Log](scripts/verify.log)

在自然边长的整数盒中，我们刻画了哪些槽允许用短时间搜索的乘性距离控制相关，并能同时替换为配套稿的全局模型。若换基后正次数互异，扩大搜索范围又能控制每一槽。对这类构型和两两差均达最高次的构型，我们证明素因子计数的联合局部极限，缩放后绝对误差在全格点上一致为 $`O((\log\log N)^{-1/3})`$。有负位移时在所有取值为正的条件下取样。证据为引用下列输入的无条件纸面推导和有限确定性核验。未作 Lean 4 形式化或独立同行评审。

In integer boxes of natural side lengths we characterize the slots admitting correlation bounds with a short time search and simultaneous substitution of the companion global model. If the positive degrees are distinct after rebasing, a longer search controls every slot. For these systems and those in which every difference has maximal degree we prove a joint local law for prime factor counts with scaled absolute error $`O((\log\log N)^{-1/3})`$ uniformly on the entire lattice. For signed shifts we condition on positivity. The evidence consists of unconditional paper arguments using the inputs below and deterministic finite checks. No Lean 4 verification or independent peer review is claimed.

## 主要结果 / Main results

固定 $`k\ge1`$ 和两两不同、常数项为零的整数多项式 $`P_0=0,P_1,\ldots,P_k`$。在 $`[N]\times[M]`$ 上均匀取 $`(x,y)`$，下式中 $`N`$ 为充分大的整数。 / Fix $`k\ge1`$ and distinct integer polynomials $`P_0=0,P_1,\ldots,P_k`$ with zero constant terms. Sample $`(x,y)`$ uniformly on $`[N]\times[M]`$ for sufficiently large integral $`N`$.

```math
\begin{gathered}
h=k+1,\quad D=\max_{i\ge1}\deg P_i,\quad M=\lfloor N^{1/D}\rfloor,\quad L=\log\log N,\\
X=N\left(16+2\sum_{i,a}\lvert [y^a]P_i\rvert\right),\qquad n_i=x+P_i(y),\qquad V=\{\min_i n_i\ge1\},\\
A_w(v)=\frac1{NM}\sum_{x\in[N],\,y\in[M]}w(y)\prod_{i=0}^k v_i(n_i).
\end{gathered}
```

所有输入模长至多一，可随 $`N`$ 改变，步权 $`w`$ 任意，另有说明的除外。各槽在非正整数上延零。乘性指 $`f(1)=1`$ 且互素时乘法成立。 / All inputs have modulus at most one and may depend on $`N`$. The step weight $`w`$ is arbitrary unless specified. Extend each slot by zero on nonpositive integers. Multiplicativity requires $`f(1)=1`$ and the product rule on coprime inputs.

```math
m_T(f;X)=\min_{\substack{q\le(\log(2X^2))^{1/125},\ \chi\bmod q\\ \lvert t\rvert\le T}}
\sum_{p\le X/2}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p},
\qquad m_0=m_{\log X},\quad m=m_{X^2}.
```

二者均为平方距离，允许诱导角色和模一角色。若 $`[y^D]P_j`$ 只出现一次，称 $`j`$ 满尺度。记 $`\mathcal F`$ 为全部槽满尺度的族，$`\mathcal D`$ 为存在一个基 $`b`$ 使所有 $`P_i-P_b`$（$`i\ne b`$）次数互异的族。 / Both distances are squared and include induced characters and the character modulo one. Slot $`j`$ is full scale when $`[y^D]P_j`$ occurs just once. In $`\mathcal F`$ all slots are full scale. In $`\mathcal D`$ some base $`b`$ makes the degrees of $`P_i-P_b`$ for $`i\ne b`$ distinct.

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| F1a, F2a · [定理 / Theorem 1.1](paper/main.pdf#page=3) | 任意族的满尺度乘性槽，其他槽任意。Any full-scale multiplicative target, other slots arbitrary. $`\lvert A_w\rvert\ll_{\mathbf P}e^{-c m_0^{1/E_s}}`$. 任意多个此类槽同时替换为全局模型的误差 / Simultaneous global replacement error $`O_{\mathbf P}(e^{-cL^{1/E_s}})`$. | [证明 / Proof §§2–4](paper/main.pdf#page=4) · [配套稿 / Companion 02](../02-quasipolynomial-us-multiplicative/paper/main.tex), A, C, Corollary 2 |
| 短差反例 / Short difference | 若 $`\deg(P_i-P_j)<D`$，两槽取 $`n^{\pm i(\log X)^2}`$。Both have $`m_0\to\infty`$, $`m=0`$, $`F=0`$, yet $`A_1=\Pr(V)+o(1)`$. 因而全槽全局替换当且仅当 / Global replacement in all slots for all inputs holds iff $`\mathbf P\in\mathcal F`$. | [解析反例 / Counterexample §3](paper/main.pdf#page=6) |
| F1b, F2b · [定理 / Theorem 1.2](paper/main.pdf#page=3) | $`\mathcal D`$ 中每一乘性槽 / Every multiplicative target in $`\mathcal D`$ has $`\lvert A_w\rvert\ll_{\mathbf P}e^{-c_*m}`$. 满尺度槽可用 / Full-scale targets allow $`e^{-c_*'m_0}`$ and global replacement error $`O_{\mathbf P}(e^{-c_*''L})`$. | [证明 / Proof §§5–6](paper/main.pdf#page=9) · $`m`$ 版本独立于 02 / The $`m`$ bound is independent of 02. |
| 局部替换 / Local replacement | 仅 $`\mathcal D`$, $`w=1`$。其余槽取分块剩余类均值。For $`\mathcal D`$, $`w=1`$ only, use local means on the remaining slots. 合计误差 / Combined error $`O_{\mathbf P}((\log X)^{-1/(8B)}+e^{-c_*''L})`$. | [格子构造 / Cells §6.3](paper/main.pdf#page=12) · $`B`$ from Shao–Wang |
| F3 · [定理 / Theorem 1.3](paper/main.pdf#page=3) | $`\mathcal D\cup\mathcal F`$，每槽任选 / In either class choose $`A_i\in\{\Omega,\omega\}`$ separately. 全格点及任意固定整数模数 / All lattice points and each fixed integer modulus $`b\ge2`$. | [相位、模类与反演 / Phase, residues and inversion §§7–10](paper/main.pdf#page=13) |

全局模型是 [§2.2](paper/main.pdf#page=5) 的 $`F(f;X)`$，先在共同长度 $`X`$ 校准，再截断零号槽。局部模型在长度 $`\lfloor\sqrt M\rfloor`$ 的块与模 $`\operatorname{lcm}(1,\ldots,\lfloor(\log X)^{1/4}\rfloor)`$ 剩余类的交上取均值，保留尾块。 / Calibrate the global model $`F(f;X)`$ at the common length $`X`$ before cutting slot zero to $`[N]`$. Local means use blocks of length $`\lfloor\sqrt M\rfloor`$ intersected with residue classes modulo $`\operatorname{lcm}(1,\ldots,\lfloor(\log X)^{1/4}\rfloor)`$, including the final partial block.

令 $`\mathbf A=(A_i(n_i))_i`$，$`\Pr_V,\mathbb E_V`$ 表示给定 $`V`$。在 $`\mathcal D`$ 中取 $`E=1`$，否则取所用 $`E_s`$ 的最大值。 / Write $`\mathbf A=(A_i(n_i))_i`$ and condition on $`V`$. Use $`E=1`$ in $`\mathcal D`$ and otherwise the largest required $`E_s`$. For every $`\mathbf a\in\mathbb Z^h`$ and $`\mathbf r\in(\mathbb Z/b\mathbb Z)^h`$,

```math
L^{h/2}\Pr_V(\mathbf A=\mathbf a)=
(2\pi)^{-h/2}\exp\left(-\sum_i\frac{(a_i-L)^2}{2L}\right)+O_{\mathbf P}(L^{-1/3}),
```

```math
\mathbb E_V[w(y)1_{\mathbf A\equiv\mathbf r\bmod b}]
=b^{-h}\mathbb E_V w(y)+O_{\mathbf P,b}(e^{-c_b L^{1/E}}).
```

取 $`b=2,w=1,A_i=\Omega`$，全部 $`2^h`$ 种 Liouville 符号各有主项 $`2^{-h}`$。非负位移时 $`V`$ 是全盒。上述局部极限无权，误差为缩放后绝对误差，未给远尾相对估计或固定步长结论。 / With $`b=2,w=1,A_i=\Omega`$, each of the $`2^h`$ Liouville sign patterns has main term $`2^{-h}`$. For nonnegative shifts $`V`$ is the whole box. The local law is unweighted with scaled absolute error. It gives neither a relative tail estimate nor a fixed-step conclusion.

## 研究背景与证明方法 / Context and proof method

- [MTW 2405.12190](https://arxiv.org/pdf/2405.12190#page=3) 定理 1.2 和随后的说明已在有满尺度槽时给出完整 Möbius、Liouville 乘积的任意负对数幂节省，定理 1.3(1) 还处理内和绝对值。负位移要区别原文的偶延拓。这里用[命题 3.1](https://arxiv.org/pdf/2405.12190#page=6) 的任意步权版本和零延拓。 / MTW Theorem 1.2 and remarks already give arbitrary logarithmic savings for full Möbius and Liouville products with a full-scale slot, and Theorem 1.3(1) treats an inner absolute value. We apply Proposition 3.1 with arbitrary step weights and zero extension for signed shifts, distinguishing the even extension in their product theorem.
- [Teräväinen 2401.03174，定理 4.1](https://arxiv.org/pdf/2401.03174#page=9) 提取步参数相位。先选择非目标基，再补次数，把相位分给各槽。[Shao–Wang 2505.16822，定理 1.3](https://arxiv.org/pdf/2505.16822#page=3) 提供非基槽慢变测试。[MRT v3，定理 1.7](https://arxiv.org/pdf/1503.05121v3#page=6) 控制固定频率短和。 / We dualize Teräväinen’s parameter estimate, choose a base different from the target before filling missing degrees, and distribute the phase. Shao–Wang detect slowly varying tests on nonbase slots. MRT v3 bounds short sums with the frequency supremum outside the integral.
- [02](../02-quasipolynomial-us-multiplicative/paper/main.tex) 定理 A、C 与推论 2 给范数、全局模型和移动等差数列界。引理 4.1 与 §5 校准时用 $`p\le X`$，距离用 $`p\le X/2`$。不同次数族的 F3 不依赖 02，另一类的高阶界依赖该预印本。 / Theorems A, C and Corollary 2 of 02 supply uniformity, model subtraction and moving progression estimates. Lemma 4.1 and §5 calibrate with $`p\le X`$, whereas the distance uses $`p\le X/2`$. F3 in $`\mathcal D`$ is independent of 02. The higher-order route for $`\mathcal F`$ uses that preprint as an input.
- 大频率用有效相位引理，小频率在同一素数共享剩余对。若 $`\rho`$ 为差多项式的模 $`p`$ 根数，协方差为 $`(\rho-1)/p^2`$，除有限个整除全部系数的素数外绝对值至多 $`D/p^2`$。 / The effective phase bound controls large frequencies. At small frequencies a shared residue pair at each prime gives covariance $`(\rho-1)/p^2`$ for $`\rho`$ roots of the difference. Its absolute value is at most $`D/p^2`$ away from the finitely many content primes. The CRT comparison pays for both the period and the number of prime tuples.
- [§11](paper/main.pdf#page=20) 以 $`(0,y^3,y^3+y^2,y^3+2y^2+y)`$ 说明未解决的混合情形。[Kravitz–Kuca–Leng 定理 1.6](https://arxiv.org/pdf/2407.08636#page=6) 给出所需盒范数方向。 / For the mixed cubic example in §11, Kravitz–Kuca–Leng give the relevant box directions. Decay for the necessary prime phases remains open here. The short-difference counterexample does not disprove F3.

**对照范围 / Comparison scope.** 截至 2026-12-13（UTC+8）定向核对上述 arXiv 原文和本地配套稿，未作穷尽检索或首创性判断。 / This comparison covers the named arXiv texts and local companion as checked on 2026-12-13 (UTC+8). It is selective and makes no priority claim.

## 构建与核验 / Build and verification

在本目录运行。实测用 CPython 3.13.5 标准库、latexmk 4.88、pdfTeX 1.40.29（TeX Live 2026）。 / Run from this directory with Python assertions enabled. The local build used CPython 3.13.5, standard library only, latexmk 4.88 and pdfTeX 1.40.29 from TeX Live 2026.

~~~sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
python3 -B scripts/verify.py | cmp scripts/verify.log -
shasum -a 256 scripts/verify.log
(cd paper && latexmk -c main.tex)
python3 -B -c 'from pathlib import Path; import runpy; errors = runpy.run_path("../../scripts/check_standard.py")["check_folder"](Path.cwd()); assert not errors, errors'
~~~

最后一条命令仅检查本目录。直接执行 `python3 -B ../../scripts/check_standard.py` 会检查所有编号目录。 / The last command checks this folder only. Running `python3 -B ../../scripts/check_standard.py` checks every numbered folder.

- [PDF](paper/main.pdf) 共 22 页，最终编译退出码 0，无 LaTeX 错误、未解析引用或超宽行。 / The final 22-page build exited 0 with no LaTeX errors, unresolved references or overfull boxes.
- [日志 / Log](scripts/verify.log) · 5,628 行 / lines · 64,330 字节 / bytes · 独立重跑 / independent replay `cmp` exit 0.
- **SHA-256** `502ca766dabe78381a9bd0a54dce477091ed0fc3eb72ea9eef1cadc05a4674f8`
- [有限核验 / Finite checks](paper/main.pdf#page=21) 包括 17,901 个多项式族、整数与循环群立方体、负位移有效域、模素数根数、CRT 矩和 Bernstein 余项预算。 / Checks cover 17,901 families, integer and cyclic cubes, the signed domain, modular roots, CRT moments and Bernstein remainder budgets. At $`N=100000,M=316`$, all 31,600,000 pairs were counted.

| 位移 / Shifts | Liouville 乘积和 / Product sum | 非空 $`\Omega`$ 格点 / Occupied cells |
| --- | ---: | ---: |
| $`0,y^2`$ | 856 | 275 |
| $`0,y,y^2`$ | −1270 | 2,776 |

有限复跑不认证渐近阈值、逆定理常数或上游证明。未运行 Lean 构建或公理审计，未声称公共 CI 或全新检出验证。 / Finite replay does not certify asymptotic thresholds, inverse-theorem constants or upstream proofs. No Lean build, axiom audit, public CI or fresh-checkout verification is claimed.

## 提交与贡献 / Contributions and milestones

以下按本地文件时间记录工作，未声明提交、合并或发布。 / These are local file timestamps for the indicated artifacts, with no claim of a commit, merge or release.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 原始推导 / Source derivation | OurGoldbachProofs · Goldbach FactGraph, `2026-12-13-wave2-f-polynomial-progressions-multiplicative/SUMMARY.md` | 2026-12-12 17:38 UTC · source |
| 审核与推导 / Proof audit and derivation | OurGoldbachProofs · [Notebook](MANUSCRIPT.md) · [Preprint](paper/main.pdf) | 2026-12-12 17:56 UTC · PDF build |
| 扩充核验 / Extended checks | OurGoldbachProofs · [Script](scripts/verify.py) · [Log](scripts/verify.log) | 2026-12-12 17:57 UTC · replay |

## 论文、引用与许可证 / Paper, citation, and license

[英文论文 / PDF](paper/main.pdf) · [源码 / Source](paper/main.tex) · [配套稿 / Companion 02](../02-quasipolynomial-us-multiplicative/README.md)

**推荐引用 / Suggested citation**

> OurGoldbachProofs. *Multiplicative functions on polynomial progressions and a uniform joint Erdős–Kac local law*. December 2026. Research preprint, `anon-manuscript/07-nonlinear-polynomial-multiplicative-llt`.

本目录沿用仓库的 [Apache-2.0 许可证](../../LICENSE)，第三方论文权利归各自权利人。 / The repository’s [Apache-2.0 license](../../LICENSE) applies here. Third-party publications retain their own rights. No version DOI or release tag is asserted.
