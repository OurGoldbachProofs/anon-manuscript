# 任意多对数短区间与移动参数的直接局部化双点 Elliott 定理 / Direct-Localized Uniform Binary Elliott Bounds on Arbitrary Polylogarithmic Short Intervals and Moving Progressions

[英文论文 / Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Derivation notebook](MANUSCRIPT.md) · [有限检查 / Tests](scripts/verify.py) · [日志 / Log](scripts/verify.log)

**中文摘要**　记 $`L=\log X,\ U=\log L`$。固定任意 $`B,D>0,\ 0<\delta<1,\ 0<\varepsilon<1/2`$。对每个 $`I\subset[X,2X]`$，长度 $`H\ge X/L^D`$，整数 $`1\le \lvert h\rvert\le L^B,\ 1\le\ell\le L^B,\ b_0\in\mathbb Z`$，研究

```math
 C_I=\frac{\ell}{H}\sum_{\substack{n\in I\\n\equiv b_0\pmod\ell}}g(n)f(n+h).
```

两函数模至多 1，满足互素积性，可随尺度变化，剩余类无互素要求。若 $`r=1,2`$ 个因子在所有 $`p>\exp(L^{1-\delta})`$ 上取 $`-1`$（M 型），则 $`\lvert C_I\rvert\ll_{B,D,\delta,\varepsilon}L^{-r/2+\varepsilon}`$。前缀同样成立。加权版 (W) 还计入带外幅度缺损。任意第一函数没有同样的统一整次界。即使第一侧是 $`\mu`$ 或 $`\lambda`$，在 $`h=\ell=1,\ I=(X,X+X/L^D]`$ 上，对第二侧取上确界也至少为 $`\gg_D U/L`$。这是基于所引预印本的无条件纸面证明，常数因 Siegel–Walfisz 无效。脚本给有限确定性检查，Lean 4.36 仅有未编译蓝图。

**English abstract**　Write $`L=\log X,\ U=\log L`$. Fix arbitrary $`B,D>0`$, $`0<\delta<1`$ and $`0<\varepsilon<1/2`$. Consider the displayed average on every $`I\subset[X,2X]`$ of length $`H\ge X/L^D`$, for integers $`1\le \lvert h\rvert\le L^B`$, $`1\le\ell\le L^B`$ and any $`b_0\in\mathbb Z`$, with no coprimality restriction on the class. Both functions are bounded in modulus by one, multiplicative on coprime inputs and allowed to vary with the scale. If $`r=1,2`$ factors equal $`-1`$ at every prime $`p>\exp(L^{1-\delta})`$ (M type), then $`\lvert C_I\rvert\ll_{B,D,\delta,\varepsilon}L^{-r/2+\varepsilon}`$. The prefix version also holds. Estimate (W) additionally counts amplitude defects outside the bands. A uniform full logarithm fails for general first factors. Even for $`\mu`$ or $`\lambda`$ on the first side, the supremum over second factors is $`\gg_D U/L`$ for $`h=\ell=1`$ and $`I=(X,X+X/L^D]`$. This is an unconditional paper proof using the cited preprints, with ineffective Siegel–Walfisz constants. Computations are deterministic finite checks. The Lean 4.36 plan is uncompiled.

## 主要结果 / Main results

| 结果 / Result | 范围与假设 / Scope and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| Tier C · GO | 每个上述区间和单个剩余类，正负移位 / Every such window and individual class, either shift sign | [Theorem 3.1 (T), §§3–7](paper/main.pdf#page=5) · 纸面证明 / Paper proof |
| Tier A · GO | 单 M 型省半次，双 M 型省整次，均允许 $`\varepsilon`$ / One or two M sides save $`1/2`$ or $`1`$ up to $`\varepsilon`$ | [Theorems 1.1–1.2 (M), (W)](paper/main.pdf#page=2) · 混合最优指数未定 / Mixed optimum open |
| Tier B · NO-GO | 一般函数、截断距离、相位 / General functions, truncated distance, phases | [Theorem 1.3, §8](paper/main.pdf#page=20) · 显式反例与双边界 / Explicit examples and bounds |
| Type A · NO-GO | 混合短窗无损 $`1/L`$，固定幂短窗及逐个多项式模数上的一致衰减 / Lossless mixed $`1/L`$, uniform decay in power windows or individual polynomial moduli | [Theorem 1.4, §9](paper/main.pdf#page=23) · 第二函数可变 / Scale-dependent second function |
| 七条推论 / Seven corollaries | Chowla 配对、符号、单频、层集、光滑权、粗糙测试、模数求和 / Pairs, signs, frequencies, levels, smooth weights, rough tests, modulus sums | [§10](paper/main.pdf#page=26) · 纸面证明 / Paper proof |

前缀取 $`1\le n\le X,\ n+h>0,\ H=X`$。For prefixes use these same restrictions and normalization. For (W), use the bands $`\mathcal P`$ of §1 and $`f_1=g,f_2=f`$. 漏筛侧集 $`\mathcal J`$ 在零、一、两侧 M 型时依次为空、唯一非 M 侧、双侧。With zero, one or two M factors, sift respectively neither side, the non-M side or both.

```math
 W_i=\sum_{p\le X}\frac{1-\lvert f_i(p)\rvert}{p}
   +1_{i\in\mathcal J}\sum_{p\in\mathcal P}\frac{\lvert f_i(p)\rvert}{p},
 \qquad \lvert C_I\rvert\le L^{o(1)}\exp(-W_1-W_2).
```

## 研究背景与证明方法 / Context and proof method

- [Lichtman, 2611.28392v1](https://arxiv.org/abs/2611.28392v1) 的定理 1.1 是相邻 Möbius 对的前缀界。推论 7.4 与 (4.8) 保留实际长度，独立推出任意固定 $`D`$ 的该特例。The adjacent Möbius result on these windows follows independently from Corollary 7.4 and (4.8) by retaining the actual length in the sieve.
- [Hughes, 2612.15815v1](https://arxiv.org/abs/2612.15815v1) 的定理 1–2 处理固定非比例仿射式，注 44 明确未做移动移位。本文复用其相位提升与行列式变换，重新核算导子、根平均、斜率格和主弧宽度。The fixed-form estimates leave moving shifts outside their stated scope. We recheck conductor splitting, root averaging, slope cells and rescaled major arcs using Hughes's phase lift and determinant transport.
- 伴随稿 *all-scales-eps-elliott* 定理 1.1 处理一般函数。令 $`T=\min(L^{1/A},e^{M_*/40})`$，其中距离见本文 (1.4)。For $`1\le h\le T^{1/100}`$ its prefix guarantee is $`O(T^{-\lambda_0})`$ with divisor $`X`$ for all moduli and $`O(T^{-\lambda_0/2})`$ with divisor $`X/\ell`$ for $`\ell\le T^{\lambda_0/4}`$. 本文的任意固定对数幂范围针对 M 型消号，不能直接移给一般相位。The larger parameter range for M-type cancellation does not transfer to arbitrary phases.
- [手稿 §§2–4](MANUSCRIPT.md) 先在原区间内处理典型项，再用偶数阶加权 Bonferroni 和 CRT 筛例外项。Only the signed error pays the factor $`X/H`$. The exceptional main term scales with $`H/\ell`$. [§§5–6](MANUSCRIPT.md) distinguish explicit counterexamples from the exact twisted-sum reduction 3A. 后者没有证明存在例外零点。No priority or Goldbach claim is made.

## 构建与核验 / Build and verification

在本目录运行，Python 3.13.5 只用标准库，TeX Live 2026 使用 pdfLaTeX、amsart 与 Latin Modern。Run from this folder with assertions enabled. The first replay preserves the supplied log.

~~~sh
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
(
  cd paper || exit 1
  export TMPDIR="$PWD" TEXMFVAR="$PWD/.texvar" TEXMFCONFIG="$PWD/.texconfig"
  /Users/disillusion/.local/bin/latexmk -pdf -interaction=nonstopmode main.tex &&
  /Users/disillusion/.local/bin/latexmk -c main.tex
)
~~~

重建日志并复核 / Regenerate and compare independently

~~~sh
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py > scripts/verify.log
/Users/disillusion/miniconda3/bin/python3 -B scripts/verify.py | cmp - scripts/verify.log
~~~

- **verify.log SHA-256** — 249509ff14360e33d9daa0b806562d2485ca618977c2f78c07d8bf55f86f36b1
- **verify.py SHA-256** — 36a2f05279d885be6fcda9014b6af4477ab42c373a9e046b9423795108a365ab
- **论文 / Paper** — 29 页，最终编译 0 错误，无未定义引用。29 pages, final build with zero errors and no unresolved references.
- **数值 / Computation** — 两次独立运行，cmp 退出码 0，日志逐字节相同。七组有限检查含 CRT、抽取、行列式、相位、参数、反例、加权筛与粗糙卷积。Two independent runs matched byte for byte (cmp exit 0). Seven finite groups check identities and examples. The decimal displays do not certify spectral cancellation, an asymptotic estimate or a continuous infimum.
- **Lean 4.36** — [附录 A](paper/main.pdf#page=27) 与 [手稿 §8](MANUSCRIPT.md) 对接 ElliottScale.lean、ClosedIntervals.lean 及六组拟建模块。Source inspection only. No Lean compilation, axiom audit or CI certification is claimed. 伴随稿 / Companion paper source SHA-256 — f7bfe93a614bc995175c766003db5e82c87e5ad3b76ffcc7fc67e2fff6655819.

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 贡献者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 原始推导与有限回放 / Source derivation and finite replay | OurGoldbachProofs · [推导与复核 / Derivation and checks](MANUSCRIPT.md) | 2026-12-13 00:23 UTC+8 / 2026-12-12 16:23 UTC · 原始推导文件修改时间 / Source note modification time |
| 移动参数审计与论文 / Uniformity audit and manuscript | OurGoldbachProofs · [main.tex](paper/main.tex) · [main.pdf](paper/main.pdf) | 2026-12-13 00:49 UTC+8 / 2026-12-12 16:49 UTC · 本地 PDF 生成 / Local PDF build |
| 确定性检查与 PDF 核验 / Deterministic replay and PDF inspection | OurGoldbachProofs · [verify.log](scripts/verify.log) | 2026-12-13 00:58 UTC+8 / 2026-12-12 16:58 UTC · cmp 退出码 0，PDF 提取正文无未解析引用 / cmp exit 0, PDF text checked |

时间记录本地工作，未据此声称公开推送、合并或优先权。These are local milestones. The draft and checks used AI assistance. No publication, commit, PR or CI event is inferred.

## 论文、引用与许可证 / Paper, citation, and license

[Binary Elliott bounds on polylogarithmic short intervals and moving progressions](paper/main.pdf) · [源码 / Source](paper/main.tex) · 作者 / Author **OurGoldbachProofs** · December 2026.

~~~bibtex
@unpublished{OurGoldbachProofs2026PolylogElliott,
  author = {{OurGoldbachProofs}},
  title  = {Binary Elliott bounds on polylogarithmic short intervals and moving progressions},
  year   = {2026},
  month  = dec,
  note   = {Preprint, anon-manuscript, tool 03}
}
~~~

本目录沿用仓库 [Apache-2.0 许可证](../LICENSE)。This folder follows the repository's [Apache-2.0 license](../LICENSE). Cited third-party works retain their own terms.
