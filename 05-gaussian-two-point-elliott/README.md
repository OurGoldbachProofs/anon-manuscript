# 高斯整数圆盘上的二点 Elliott 估计与全尺度局部极限 / Two-point Elliott correlations and local limits in the Gaussian integers

**中文摘要。** 在 $`\mathbb Z[i]`$ 上，对两个模不超过一的互素积性函数，给出任意剩余类中普通圆盘二点平均的定量估计。第一函数与相容 Hecke 角色的平方距离决定节省及允许的移动位移。第二函数无距离假设。位移一、模一时，在每个充分大的实尺度上，完整素因子计数的差值和联合单点概率具有一致局部极限，误差分别为 $`O(U^{-5/8})`$ 和 $`O(U^{-9/8})`$，其中 $`U=\log\log X`$。另给出除数个数相等的渐近式及 Liouville、Möbius 各四个非零符号对的密度。Möbius 主项含双平方自由密度。证据为使用伴随手稿 04 的纸面证明与有限数值回放。未经同行评议，未做 Lean 核验。

**English abstract.** For two 1-bounded functions on $`\mathbb Z[i]`$ multiplicative on coprime arguments, we give a quantitative bound for ordinary two-point disk averages in any residue class. The squared distance of the first function from compatible Hecke characters determines the saving and the allowed moving shift. There is no distance hypothesis on the second function. At shift one and modulus one, at every sufficiently large real scale, the difference and joint atoms of the full prime factor counts have uniform local limits with errors $`O(U^{-5/8})`$ and $`O(U^{-9/8})`$, respectively, where $`U=\log\log X`$. We also give an asymptotic for equal divisor counts and the four nonzero sign densities for each of Liouville and Möbius. The Möbius main term includes the double squarefree density. Evidence consists of a paper proof using companion manuscript 04 and finite numerical replay. The work has not undergone peer review or Lean verification.

[英文论文 / PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Derivations](MANUSCRIPT.md) · [脚本 / Checks](scripts/verify.py) · [日志 / Log](scripts/verify.log)

## 主要结果 / Main results

### A1　普通平均 / Ordinary averages

写 $`G=\mathbb Z[i]`$，$`Nz=\lvert z\rvert^2`$，$`P=N\mathfrak p`$，$`\ell=\log X`$。按素理想求和，分裂素的两个理想分别计数。两个函数可以随实数 $`X\ge3`$ 改变，在零处延拓为零。若单位上 $`f(u)=u^j`$，$`0\le j<4`$，令 $`f^\circ((z))=f(z)e^{-ij\arg z}`$，恒零函数取 $`j=0`$。<br>
Write $`G=\mathbb Z[i]`$, $`Nz=\lvert z\rvert^2`$, $`P=N\mathfrak p`$, $`\ell=\log X`$. Sum over prime ideals, counting both ideals over a split prime. Both functions may vary with real $`X\ge3`$ and are extended by zero at zero. For unit type $`f(u)=u^j`$, $`0\le j<4`$, use $`f^\circ((z))=f(z)e^{-ij\arg z}`$, taking $`j=0`$ for the zero function.

```math
D_f=\inf_{\chi,m,t}\sum_{P\le X}
\frac{1-\Re(f^\circ(\mathfrak p)\overline{\chi(\varpi)}e^{-im\arg\varpi}P^{-it})}{P},
\qquad(\varpi)=\mathfrak p .
```

$`\chi`$ 遍历模理想范数至 $`Q`$ 的有限乘法角色，在不可逆类延零。对每个单位要求 $`\chi(u)u^m=1`$。默认窗口与可替代的充分窗口如下。<br>
Use all finite multiplicative characters of modulus norm at most $`Q`$, extended by zero on nonunits, with $`\chi(u)u^m=1`$ for every unit. The default and alternative sufficient windows are

```math
\begin{gathered}
m\in\mathbb Z,\quad \lvert m\rvert\le M,\qquad t\in\mathbb R,\quad \lvert t\rvert\le T,\\
Q=(\log(2X^2))^{1/125},\quad M=T=X^2,\\
\text{or}\qquad Q\ge\ell^{4/A},\quad \min(M,T)\ge4\ell^{30/A}\sqrt X+20\ell .
\end{gathered}
```

```math
 A=200000,\quad W=e^{1000},\quad b=\frac{1}{200000W},\quad
 \nu=b/2,\quad L=\min(\ell^{1/A},e^{D_{f_1}/40}).
```

对任意非零整理想 $`\lambda`$、$`l=N\lambda`$、$`\beta\in G`$ 和 $`1\le N\eta\le L^{1/100}`$，定义全盘归一化平均。无需剩余类互素。<br>
For any nonzero integral ideal $`\lambda`$, $`l=N\lambda`$, $`\beta\in G`$ and $`1\le N\eta\le L^{1/100}`$, define the disk-normalized average. The residue class need not be reduced.

```math
 F(X)=\frac1{\pi X}\sum_{\substack{Nz\le X\\z\equiv\beta\bmod\lambda}} f_1(z)f_2(z+\eta).
```

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
|---|---|---|
| $`\lvert F(X)\rvert\ll L^{-b}`$ | 任意 $`l`$ / any $`l`$ | 纸面证明 / Paper proof, Thm 1.1, §§2–8 |
| $`l\lvert F(X)\rvert\ll e^{-\nu D_{f_1}/40}+\ell^{-\nu/A}`$ | $`l\le L^{b/4}`$ | Thm 1.1, Eq. (1.4) |
| 固定位移和模数 / Fixed shift and modulus | 固定 $`\eta\ne0,\lambda`$ 时两式均去掉移动限制，常数可依赖二者 / Both bounds without the moving restrictions, constants may depend on the fixed pair | Thm 1.1 |

### A2　完整计数与符号 / Full counts and signs

均匀取 $`Nz\le X`$、$`z(z+1)\ne0`$ 的元素。两端 $`F_j`$ 各自在 $`z+j`$ 处任选理想素因子计数 $`\Omega`$（计重数）或 $`\omega`$（不计重数）。令 $`\tau`$ 为理想除数个数，$`\lambda_L=(-1)^\Omega`$，$`\mu`$ 为理想 Möbius 函数。下表对全部整数 $`m,k_0,k_1`$ 及 $`s,t\in\{-1,1\}`$ 一致。<br>
Sample elements uniformly with $`Nz\le X`$ and $`z(z+1)\ne0`$. At each $`z+j`$ choose $`F_j`$ separately as the ideal prime count $`\Omega`$ with multiplicities or $`\omega`$ without them. Use the ideal divisor count $`\tau`$, $`\lambda_L=(-1)^\Omega`$ and ideal Möbius function $`\mu`$. Bounds are uniform over all integers $`m,k_0,k_1`$ and $`s,t\in\{-1,1\}`$.

```math
 C_{\rm sf}=\prod_{\mathfrak p}(1-2/P^2),\qquad
 \gamma=\nu\min(1/A,1/2560).
```

| 结果 / Result | 范围与假设及概率 / Scope, assumptions and probability | 状态与证据 / Status and evidence |
|---|---|---|
| 差值 / Difference $`F_1-F_0=m`$ | $`e^{-m^2/(4U)}/(2\sqrt{\pi U})+O(U^{-5/8})`$，等值 / equality at $`m=0`$ | Thm 1.2, §§9–10 |
| 联合 / Joint $`(F_0,F_1)=(k_0,k_1)`$ | $`\exp(-((k_0-U)^2+(k_1-U)^2)/(2U))/(2\pi U)+O(U^{-9/8})`$ | Thm 1.2, Eq. (1.6) |
| $`\tau(z)=\tau(z+1)`$ | $`c_\tau/(2\sqrt{\pi U})+O(U^{-5/8})`$, $`0<c_\tau<1`$ | Thm 1.2, local odd parts / 局部奇部 Eq. (11.2) |
| Liouville $`(s,t)`$ | $`1/4+O(\ell^{-\gamma})`$ | Thm 1.2, §11 |
| Möbius $`(s,t)`$ | $`C_{\rm sf}/4+O(\ell^{-\gamma})`$，双平方自由条件下 / given both squarefree $`1/4+O(\ell^{-\gamma})`$ | Thm 1.2, §11 |

仅模 $`(1+i)^2`$ 的 $`0,-1`$ 两类就迫使一端为零。A2 不将相同中心推广到会强制高素幂的任意移动余类。<br>
The two classes $`0,-1`$ modulo $`(1+i)^2`$ already force one zero. A2 makes no claim of the same centering on moving classes that can force high prime powers.

## 研究背景与证明方法 / Context and proof method

[伴随手稿 04 / Companion manuscript 04](../04-numberfield-kubilius-and-2d-mrt/paper/main.tex) 的定理 1.2 给出完整计数反集中上界和截断计数局部极限。本文用 A1 控制截口外的频率，从而给出完整计数主项。[Tao–Teräväinen](https://arxiv.org/abs/2512.01739v2) 的几乎所有尺度等值结果与 [Andreevski](https://arxiv.org/abs/2610.28328) 在对数密度一尺度集上的联合局部极限针对有理整数。这里按高斯格点计数。没有历史优先权声明。

Theorem 1.2 of 04 gives concentration bounds for full counts and local limits for truncated ones. A1 controls frequencies outside a shrinking neighborhood of zero, giving main terms for the full counts. The almost-all-scale equalities of Tao–Teräväinen and the joint local limit on a set of logarithmic density one of Andreevski concern rational integers. Here the sample consists of Gaussian lattice points. No priority claim is made.

- **分析输入 / Analytic inputs.** 04 定理 1.1 提供小素赋值耦合，定理 1.3 和 §11 处理先除公因子再开的固定短盒，引理 5.1 提供一致素和。04 的证明使用 [Kuś 定理 1.1](https://arxiv.org/pdf/2605.19105v2)、[Kai 定理 1.2.1](https://arxiv.org/pdf/2209.11816#page=2) 和 [Coleman 无零区](https://doi.org/10.1112/S0025579300013000) 在 [Khale 等定理 2.5](https://arxiv.org/pdf/2008.09677#page=10) 中的表述。  
  We use 04 Theorem 1.1 for small-prime coupling, Theorem 1.3 and §11 for fixed short boxes after division, and Lemma 5.1 for uniform prime sums. Its inputs include the Kuś preprint, Mitsui's theorem as stated by Kai, and Coleman's region as stated by Khale et al.
- **图方法 / Graph method.** 参考 [OpenAI 固定版本文件 02、04–07](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative) 与 [Braverman 推论 2](https://www.cs.toronto.edu/~mbraverm/FoolAC0v7.pdf)。素元固定后按实际复向量行走，填充因子只按范数分箱。保留逐词带符号期望，用极小禁止路径、三角消元和森林编码控制重复访问，倒序求和后才作谱转移。  
  Following the cited graph method and circuit bound, we keep actual complex steps from fixed generators and bin padding by norm. Signed expectations are taken word by word. Minimal forbidden paths, triangular elimination and a forest encoding control repeated visits before backward summation and spectral transfer.

## 构建与核验 / Build and verification

在本目录运行。可替换为等价的本地可执行文件。首次比较保留已发布日志，第二组命令重生成日志。  
Run from this directory with equivalent local paths if needed. The first comparison preserves the supplied log. The next commands regenerate and replay it.

~~~sh
set -eo pipefail
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp scripts/verify.log -
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py > scripts/verify.log
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp scripts/verify.log -
shasum -a 256 scripts/verify.log
(
  cd paper
  /Users/disillusion/.local/bin/latexmk -pdf -interaction=nonstopmode main.tex
  /Users/disillusion/.local/bin/latexmk -c main.tex
)
/Users/disillusion/miniconda3/bin/python3 -B ../scripts/check_standard.py
~~~

| 文件 / File | SHA-256 |
|---|---|
| [scripts/verify.log](scripts/verify.log) | `c4b253e2e54cf717c4a516b5dafc032f61a4fde670608ab794620c3c81288f01` |
| [scripts/verify.py](scripts/verify.py) | `64ffb87f54469c1e29bfaa716cc2de3ac3221d8c8c22b3d94861335339a9c4b2` |

本地 CPython 3.13.5，仅用标准库，独立进程回放与原始日志逐字节一致，比较退出码为 0。TeX Live 2026、pdfTeX 1.40.29、latexmk 4.88 从无辅助文件状态运行三轮，最终 28 页，零错误，无未定义引用。核对了 PDF 全文和作者元数据，清理了辅助文件。最后一行检查整个仓库的编号目录。

Local CPython 3.13.5 with the standard library produced a byte-identical replay in separate processes, matching the original log with comparison exit code 0. TeX Live 2026, pdfTeX 1.40.29 and latexmk 4.88 ran three passes starting without auxiliary files. The final 28 pages have zero compilation errors and no unresolved references. PDF text and author metadata were checked and auxiliary files removed. The last command checks all numbered folders in the repository.

论文 §12 区分整数与有理数检验、浮点诊断和渐近证明。长度 4、6 分别检查 104、2240 对闭词。有限填充集合、圆盘数据及零自由区参数余量不能验证渐近界。浮点末位可能随平台改变。未做独立检出、CI、Lean 编译或公理审计。  
Section 12 distinguishes integer and rational checks, floating-point diagnostics and asymptotic proofs. The script checks 104 and 2240 pairs of walks of total lengths 4 and 6. Finite padding sets, disk counts and zero-free width margins cannot certify asymptotics. Floating-point last digits may vary by platform. No separate checkout, CI, Lean compilation or axiom audit was performed.

## 提交与贡献 / Contributions and milestones

下表记录本地复核事件，未创建提交或发布版本。项目提供高斯二点推导和原始实验，OpenAI Codex 辅助审稿、推导、撰写及核验。  
These are local verification events. No commit or release was created. The project supplied the Gaussian derivations and original experiments. OpenAI Codex assisted with the audit, derivations, writing and checks.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
|---|---|---|
| 图估计与解析窗口复核 / Graph and analytic window audit | OurGoldbachProofs · [手稿 / Notebook](MANUSCRIPT.md) | 2026-12-13 02:03 UTC+08:00，手稿整理 / Notebook assembly |
| 两列见证、有限实验与逐字节回放 / Two-column witness and byte replay | OurGoldbachProofs · [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) | 2026-12-13 02:04 UTC+08:00，比较通过 / Matched |
| 清洁编译与引用检查 / Clean build and reference checks | OurGoldbachProofs · [PDF](paper/main.pdf) | 2026-12-13 02:05 UTC+08:00，编译通过 / Built |

## 论文、引用与许可证 / Paper, citation, and license

[英文论文 / Paper](paper/main.pdf) · [源码 / Source](paper/main.tex) · [参考文献 / References](paper/main.pdf#page=27)

建议引用 / Suggested citation

> OurGoldbachProofs. *Two-point Elliott correlations and local limits in the Gaussian integers*. Preprint, December 2026. OurGoldbachProofs/anon-manuscript, 05-gaussian-two-point-elliott.

本目录沿用仓库 [Apache-2.0 许可证](../LICENSE)。未提供本预印本的独立 DOI 或发行标签。  
This directory uses the repository's [Apache-2.0 license](../LICENSE). No separate DOI or release tag is supplied for this preprint.
