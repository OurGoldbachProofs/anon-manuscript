# Walsh–Dirichlet 顶层的酉性与秩二分 / Walsh–Dirichlet top-shell unitarity and rank dichotomy

## 主要结果 / Main results

对每个整数 $`k\ge7`$，记 / For every integer $`k\ge7`$, put

```math
p=\lfloor(k-3)/2\rfloor,\quad q=\lceil(k-3)/2\rceil,\quad L=D_1=2^p,\quad H=D_2=2^q,\quad D=LH.
```

$`U`$ 是模 $`2^k`$ 的顶层偶 Walsh 与本原偶 Dirichlet 字符的换基矩阵。两个自由指标均以 $`L`$ 为基切成高低两段，低段取 $`L`$ 个值。下列各式均为无条件精确恒等式。

$`U`$ changes basis between even top-shell Walsh characters and primitive even Dirichlet characters modulo $`2^k`$. Split each free index into a high part and a low part of size $`L`$. The identities below are exact and unconditional.

| 行与列 / Rows and columns | 大小 / Shape | Lean 结论 / Result |
|---|---|---|
| $`U`$ · $`(r_h,r_l)`$ vs. $`(m_h,m_l)`$ | $`D\times D`$ | $`U^*U=I`$ · `WD.unitary` |
| $`V_1`$ · $`(r_h,m_h)`$ vs. $`(r_l,m_l)`$ | $`H^2\times L^2`$ | $`V_1^*V_1=(H/L)I`$ · `WD.gram` |
| $`V_2`$ · $`(r_h,m_l)`$ vs. $`(r_l,m_h)`$ | $`D\times D`$ | $`V_2=AB`$, $`\operatorname{rank}A=\operatorname{rank}B=\operatorname{rank}V_2=H`$ · `WD.factor`, `WD.fullA`, `WD.fullB`, `WD.exactRank` |

**归一化。** 奇数 $`k`$ 时 $`V_1`$ 双侧酉。偶数 $`k`$ 时原矩阵的 Gram 矩阵为 $`2I`$，$`V_1/\sqrt2`$ 才是等距映射。以 $`k=8`$ 为例，重排保留 Frobenius 范数平方 $`32`$，而 $`I_{16}`$ 的迹仅为 $`16`$。这里的“两种酉性”指 $`U,V_1`$，第三种重排 $`V_2`$ 秩亏。

**Normalization.** For odd $`k`$, $`V_1`$ is unitary on both sides. For even $`k`$, its Gram matrix is $`2I`$ and $`V_1/\sqrt2`$ is an isometry. At $`k=8`$, reshaping preserves squared Frobenius norm $`32`$, while $`I_{16}`$ has trace $`16`$. The two unitary cuts for odd $`k`$ are $`U,V_1`$. The third cut $`V_2`$ is rank deficient, so the tensor fails any definition of 2-unitarity requiring all three cuts.

## 研究背景与证明方法 / Context and proof method

来源为 Route 1 §3.2A 和 Exp 5A（$`k=7,\ldots,12`$）。探针用 `reshape(L,H,L,H)`，偶数 $`k`$ 时与此处的 `(H,L,H,L)` 位界不同。Lean 直接以代表元 $`1+4x`$（$`0\le x<D`$）定义矩阵，使用负指数与 $`1/D`$。从探针的全和式约化到此定义的理由是取负同时保持两个偶字符，平移 $`2^{k-1}`$ 同时改变两者符号。固定首尾位后，Walsh 掩码的最高位为 1，最低位由偶校验决定。此约化解释和 Python 索引对应关系未在 Lean 中另行形式化。

Route 1 §3.2A and Exp 5A sampled $`k=7,\ldots,12`$. The probe's `reshape(L,H,L,H)` uses a different bit boundary for even $`k`$ from the requested `(H,L,H,L)`. Lean defines the matrix on representatives $`1+4x`$ for $`0\le x<D`$, with negative exponent and normalization $`1/D`$. In the full sum, negation preserves both even characters and translation by $`2^{k-1}`$ flips both signs. The Walsh mask has top bit 1 and parity determines its bottom bit. This reduction and the Python indexing correspondence are explanatory, outside the Lean proof.

### 中点线性化三步 / Three midpoint steps

1. 令 $`a=1+4i`$，$`5^H=1+4Hd`$，其中 $`d`$ 为奇数。因 $`(4H)^2\equiv0\pmod{2^k}`$，有 $`5^{Ht}\equiv1+4Hdt`$。 / Write $`a=1+4i`$ and $`5^H=1+4Hd`$ with odd $`d`$. The square vanishes modulo $`2^k`$, so the binomial expansion stops at the linear term.
2. 令 $`u=\log_5 a`$，$`c=(ad)^{-1}\bmod 2L`$。则 $`\log_5(a+4Hy)\equiv u+Hcy\pmod{2D}`$。 / Multiply by $`5^u`$ and use the exact order $`2D`$ of 5. The same lemma applies at the earlier step $`4L=2^{p+2}`$ by exchanging $`p,q`$.
3. 令 $`z=\exp(-2\pi\mathrm i/(2D))`$，$`m=m_l+Lm_h`$。 / Splitting the frequency gives

```math
z^{(2m+1)(u+Hcy)}=z^{(2m_l+1)u}\,(z^{2L})^{um_h}\,(z^H)^{(2m_l+1)cy}.
```

偶数 $`k`$ 时从 $`4L`$ 到 $`4H`$ 吸收了高段的最低位，否则会留下 $`(-1)^{m_h y}`$。固定 $`i<H`$ 后第三步给出一个秩一项。高频正交给出 $`B`$ 满行秩。Walsh 变换后按 $`c\bmod 2L`$ 分组，同组满足 $`4i\equiv4j\pmod{2L}`$，至多四项。前四个低频的 Vandermonde 矩区分各项，故 $`A`$ 满列秩。对 $`V_1`$ 逐次求和得到上表的 Gram 系数。

For even $`k`$, moving from $`4L`$ to $`4H`$ absorbs one bit that would leave a factor $`(-1)^{m_h y}`$. Each $`i<H`$ gives one outer product. High-frequency orthogonality gives full row rank of $`B`$. After the Walsh transform, equal slopes modulo $`2L`$ imply $`4i\equiv4j\pmod{2L}`$. Each group has at most four terms, separated by Vandermonde moments at the first four low frequencies. Thus $`A`$ has full column rank. Successive orthogonality sums yield the stated Gram factor for $`V_1`$.

本工具属于 `walsh-dirichlet-uncertainty` 的二进调和分析，不突破 Goldbach 奇偶障碍。 / This structural result in 2-adic harmonic analysis for `walsh-dirichlet-uncertainty` does not break the Goldbach parity barrier.

## 构建与核验 / Build and verification

- [Midpoint](lean/Midpoint.lean) · 离散对数 / discrete logarithm, `WD.midpoint`
- [Characters](lean/Characters.lean) · 正交与相位分离 / orthogonality and `WD.separate`
- [Cuts](lean/Cuts.lean) · 代表元和与切分 / `WD.shell`, `WD.isometry`, `WD.square`, `WD.normalized_isometry`
- [Rank](lean/Rank.lean) · 满秩 / full rank
- [Shell](lean/Shell.lean) · 总定理与偶数情形 / `WD.dichotomy`, `WD.odd_cut`, `WD.even_obstruction`
- [VerifyAll](lean/VerifyAll.lean) · 逐条审计 / per-declaration audit

在远端 Linux 的本工具目录运行，首次构建需取得依赖。 / Run from the tool directory on remote Linux. A fresh build needs dependencies.

```bash
cd lean
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true VerifyAll.lean
```

`moark` 使用 Lean 4.36.0 与 Mathlib v4.36.0（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）缓存，按上列顺序直接编译，零错误、零警告。 / On `moark`, direct compilation in the order above with cached Mathlib and warnings treated as errors passed. All 60 declarations use only the listed standard axioms.

<details>
<summary>完整公理输出 / Exact #print axioms output</summary>

```text
'WD.five' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.low' depends on axioms: [propext]
'WD.expand' depends on axioms: [propext]
'WD.existsLog' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.log_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.cop' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.oddA' depends on axioms: [propext]
'WD.slope_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.invSlope' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.oddC' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.square_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.injectU' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.ws' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.wc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.wort' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.phaseEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.normPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.tones' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.highOrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.waveOrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.ftGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.leftGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.lowGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.total' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.normalized_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.oddTones' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.filterFT' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.small' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.wzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.fullA' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.fullB' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.exactRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.pairOrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.rowsHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.ampGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.odd_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'WD.even_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## 提交与贡献 / Contributions and milestones

2026-12-13 · OurGoldbachProofs · 将有限探针提升为全参数证明，修正偶数情形的归一化。 / Proved the all-parameter identities and corrected the even-case normalization. No historical priority claim.

## 论文、引用与许可证 / Paper, citation, and license

轻量 Lean 工具，无单独论文。请引用目录、版本提交和定理名。 / Lightweight Lean tool without a separate paper. Cite OurGoldbachProofs, this directory, the commit and theorem name. [Apache-2.0](../../LICENSE).
