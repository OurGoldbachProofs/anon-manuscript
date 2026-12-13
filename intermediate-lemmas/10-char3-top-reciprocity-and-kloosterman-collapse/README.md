# 特征 3 的顶次互反与 Kloosterman 化简 / Top-degree reciprocity and Kloosterman reduction in characteristic three

## 主要结果 / Main results

令 $`R=\mathbb F_3[u]`$，$`M\ge1`$。下文的顶次条件为 / Let $`R=\mathbb F_3[u]`$ and $`M\ge1`$. The top-degree assumptions are

```math
\deg A<M,\quad \deg B\le M-1,\quad \deg C=M-1,\quad C\ne0,\quad (B,C)=1.
```

记 / Write

```math
P=B^3-uC^3,\quad A_\pm=A\pm u^M,\quad K_\pm=CA_\pm-B^2,\quad
V_\pm=BA_\pm-uC^2,\quad Q_\pm=A_\pm^3-uB^3.
```

### 消元与符号 / Elimination and signs

[Elimination](lean/Elimination.lean) 的 `gap`、`productK`、`eliminate`、`vCongruence` 和 `cyclic` 只用多项式运算。若 $`C\beta\equiv B^2\bmod P`$，则 / These polynomial identities hold without degree assumptions. For any representative satisfying $`C\beta\equiv B^2\bmod P`$,

```math
K_+-K_-=-u^M C,\qquad K_+K_-=(CA-B^2)^2-C^2u^{2M}
\equiv C^2((A-\beta)^2-u^{2M})\pmod P,
```

```math
P\equiv CV_\pm\pmod{K_\pm},\qquad A_\pm^3 P\equiv B^3 Q_\pm\pmod{K_\pm}.
```

顶次时 `topDegree`、`topLocks` 给出 / At the top degree these theorems give

```math
r=\deg P=3M-2,\quad \deg K_\pm=2M-1,\quad
\operatorname{lc}(K_\pm)=\pm\operatorname{lc}(C).
```

[TopResultant](lean/TopResultant.lean) 的 `rawProduct` 与 `topSign` 区分原始结式和首一化的二次特征。以 $`\mathbb F_3`$ 中的 $`0,1,-1`$ 记录符号。 / We distinguish raw resultants from the quadratic character of a monic modulus, encoding signs as $`0,1,-1`$ in $`\mathbb F_3`$.

```math
\chi_D(f)=\operatorname{Res}(D/\operatorname{lc}D,f),\qquad
\operatorname{Res}(K_+,C)\operatorname{Res}(K_-,C)=1,\qquad
\chi_{K_+}(C)\chi_{K_-}(C)=(-1)^{M-1}.
```

两原始结式相等且非零。首一化引入的因子为 $`(-\operatorname{lc}(C)^2)^{-(M-1)}`$。[VForm](lean/VForm.lean) 的 `betaForm` 和 `signedV` 合起来给出下式，允许特征为零。 / The equal nonzero raw resultants acquire the factor $`(-\operatorname{lc}(C)^2)^{-(M-1)}`$ under monic normalization. Combining the two character identities gives, including vanishing character values,

```math
(-1)^{M+r}\chi_P((A-\beta)^2-u^{2M})
=(-1)^{M+r}\chi_P(K_+K_-)=-\chi_{K_+}(V_+)\chi_{K_-}(V_-).
```

### 留数与互反 / Residues and reciprocity

[Residue](lean/Residue.lean) 用余式定义 $`u^{-1}`$ 的系数，非零常数模数的留数为零。 / The remainder defines the coefficient of $`u^{-1}`$, zero for a nonzero constant modulus.

```math
\rho_D(f)=\frac{[u^{\deg D-1}](f\bmod D)}{\operatorname{lc}D},\qquad
\psi_D(f)=\exp(2\pi i\,\rho_D(f)/3).
```

[Reciprocity](lean/Reciprocity.lean) 的 `representatives` 由互素性给出 $`\beta,b`$，满足 $`C\beta\equiv B^2\bmod P`$、$`Bb\equiv1\bmod C`$。`reciprocity` 仅要求互素、$`PC\ne0`$ 和下列次数界。`topReciprocity` 证明顶次时所有 $`\deg h<2M-2`$ 都满足结论，包括 $`M=1`$ 时的零频率。 / Coprimality supplies the representatives above. For $`PC\ne0`$, the degree bound below suffices. At the top degree the result holds for every $`\deg h<2M-2`$, including the sole frequency zero when $`M=1`$.

```math
\deg(hB^2)<\deg(PC)-1\quad\Longrightarrow\quad
\rho_{PC}(hB^2)=0,\qquad \psi_P(h\beta)=\psi_C(-hb).
```

### 有限域与 Poisson 求和 / Finite fields and Poisson summation

[Kloosterman](lean/Kloosterman.lean) 的 `besselKloosterman` 适用于任意奇特征有限域 $`F`$、其二次特征 $`\chi`$、任意非平凡加性特征 $`\psi`$ 及任意 $`a\in F`$。 / For every finite field $`F`$ of odd characteristic, its quadratic character $`\chi`$, any nontrivial additive character $`\psi`$, and all $`a\in F`$,

```math
\sum_{z\in F}\chi(z^2-1)\psi(az)
=L_\psi(a):=\sum_{t\in F^\times}\psi((a/2)t+(a/2)t^{-1})-\lvert F\rvert\mathbf1_{a=0}.
```

`klFactorThree` 在特征 3 将 $`a/2`$ 化为 $`-a`$。[Product](lean/Product.lean) 的 `productCollapse` 对任意有限域乘积逐项分解，非零位移 $`d_i`$ 将参数变为 $`a_i d_i`$。`productTransform` 也处理 $`d_i=0`$，此时局部因子为 $`\lvert F_i\rvert\mathbf1_{a_i=0}-1`$。 / In characteristic three $`a/2=-a`$. The transform splits over any finite product of odd finite fields. A nonzero shift $`d_i`$ scales the argument to $`a_i d_i`$. A zero shift gives $`\lvert F_i\rvert\mathbf1_{a_i=0}-1`$.

[Coordinates](lean/Coordinates.lean) 以乘积坐标为输入，即环同态 $`c:R\to\prod_i F_i`$ 的核为 $`(P)`$，它在 $`\deg x<r`$ 上为双射。令 $`\psi_i`$ 为 $`\psi_P`$ 在第 $`i`$ 个坐标上的限制，$`\Xi(f)=\prod_i\chi_i(c_i(f))`$。另设 $`B(0)\ne0`$。[Collapse](lean/Collapse.lean) 的 `poissonKloosterman` 证明 / Use a CRT presentation, a ring homomorphism $`c:R\to\prod_i F_i`$ with kernel $`(P)`$ bijective on representatives of degree below $`r`$. Let $`\psi_i`$ be the restriction of $`\psi_P`$ to coordinate $`i`$, and $`\Xi(f)=\prod_i\chi_i(c_i(f))`$. Assuming also $`B(0)\ne0`$, the signed character sum satisfies

```math
(-1)^{M+r}\sum_{\deg A<M}\Xi((A-\beta)^2-u^{2M})
=\frac{(-1)^{M+r}}{3^{2M-2}}\sum_{\deg h<2M-2}
\psi_C(-hb)\prod_i L_{\psi_i}(c_i(h)c_i(u^M)).
```

`componentTwist` 证明，若 $`P=Ep`$ 且 $`Ev`$ 是第 $`i`$ 个 CRT 幂等元，则 $`\psi_i(c_i(f))=\psi_p(vf)`$。余因子逆元已包含在 $`\psi_i`$ 中。 / If $`P=Ep`$ and $`Ev`$ is the coordinate idempotent, the local character already incorporates the inverse cofactor via $`\psi_i(c_i(f))=\psi_p(vf)`$.

## 研究背景与证明方法 / Context and proof method

本工具取自 Wave-3B 报告第 1 节及其 `probe_wave3b_q3_reciprocity.py`。`partialFraction` 先通分，再用余式系数消去低次项。`midpointCount` 把 $`t\mapsto(t+t^{-1})/2`$ 的纤维与 $`x^2=z^2-1`$ 的根配对。[Poisson](lean/Poisson.lean) 的 `separates` 用单项式把最高项移至 $`u^{r-1}`$，由此证明短区间正交性及任意复权的 `poisson` 公式。 / The source is Wave-3B section 1 and its probe. Clearing denominators reduces reciprocity to a missing coefficient. The midpoint fibers correspond to roots of $`x^2=z^2-1`$. Shifting a leading term to $`u^{r-1}`$ by a monomial gives orthogonality and finite Poisson summation for arbitrary complex weights.

形式化范围止于上述恒等式。乘积版直接使用 CRT 坐标，未从因式分解构造坐标，也未形式化 $`\Xi`$ 与结式特征的等价、原始 Möbius 乘积的判别式公式或平均消去估计。 / The product version takes CRT coordinates as input. Constructing them from a factorization, identifying $`\Xi`$ with the resultant character, deriving the original Möbius product from discriminants, and estimating cancellation in averages are outside these proofs.

## 构建与核验 / Build and verification

在远端 Linux 的工具目录运行。 / Run from this tool directory on remote Linux.

```bash
cd lean
lake update
lake exe cache get
lake env bash -ec 'for m in Elimination TopResultant VForm Residue Reciprocity Kloosterman Product Poisson Coordinates Collapse VerifyAll; do
  LEAN_PATH=".:$LEAN_PATH" lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done'
```

`moark` 使用 Lean 4.36.0 和 Mathlib v4.36.0 缓存（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），按上列顺序直接编译，零错误、零警告。[VerifyAll](lean/VerifyAll.lean) 覆盖 52 条定理和 19 个其他声明。 / Direct compilation on `moark` with the pinned versions and cached Mathlib above produced zero errors and warnings. The audit covers 52 theorems and 19 other declarations.

<details>
<summary>逐条公理输出 / Exact #print axioms output</summary>

```text
'Top3.P' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.V' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.productK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.vCongruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.topDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.lockK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.topLocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.squareUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.equalResultants' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.rawProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.chiFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.topSign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.chiPad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.chiMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.chiCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.pairedFlip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.betaForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.signedV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.res' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.psi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.resAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.psiAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.resCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.resScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.resShort' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.partialFraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.coprimePC' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.topReciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.midpoint' depends on axioms: [propext, Quot.sound]
'Top3.midpointCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.kl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.klFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.fieldOrthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.besselKloosterman' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.klFactorThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.scaledBessel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.zeroShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.localFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.productTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.productCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.boxFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.boxCard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.psiZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.dualChar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.boxOrthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.poisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.unitShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.oddCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.reps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.liftSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.samePhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.phaseReduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.component' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.componentNontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.componentTwist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.splitPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.Coordinates.completeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Top3.poissonKloosterman' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## 提交与贡献 / Contributions and milestones

2026-12-13 · OurGoldbachProofs · 形式化顶次互反、局部变换和有限 Poisson 求和。无历史优先权声明。 / Formalized top-degree reciprocity, local transforms and finite Poisson summation. No claim of historical priority.

## 论文、引用与许可证 / Paper, citation, and license

轻量 Lean 工具，无单独论文。请引用组织、目录、提交与定理名。 / Lightweight Lean tool without a separate paper. Cite OurGoldbachProofs, the directory, commit and theorem name. [Apache-2.0](../../LICENSE).
