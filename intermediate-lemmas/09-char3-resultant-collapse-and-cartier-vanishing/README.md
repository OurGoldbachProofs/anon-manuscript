# 特征 3 的结式降维与 Cartier 消失条件 / Resultant collapse in characteristic three and conditions for Cartier vanishing

## 主要结果 / Main results

**范围。** 以下各式使用 Mathlib 的 Sylvester 行列式。$`R_{m,r}(W,P)`$ 指指定次数的结式，$`\mathrm{Res}(W,P)`$ 使用两式各自的 `natDegree`。09 对 Route 2 第 1、2.1、2.3 节 的猜想给出证明和反例。尤其是按实际次数求和时，恰当导数条件和 $`r<pM`$ 合起来仍不足以保证消失。

**Scope.** We use Mathlib's Sylvester determinant. $`R_{m,r}(W,P)`$ uses specified degrees and $`\mathrm{Res}(W,P)`$ uses the two actual `natDegree` values. This tool proves and tests claims from Route 2 sections 1, 2.1 and 2.3. For actual degrees, being an exact derivative with $`r<pM`$ does not suffice for vanishing.

### 三个槽位 / Three slots

在特征 3 交换环上令 $`u=T^3`$，记 $`L(a)=a(T^3)`$。以下公式不要求系数满足 $`x^3=x`$。 / Over any commutative ring of characteristic three put $`u=T^3`$ and $`L(a)=a(T^3)`$. Coefficients need not satisfy $`x^3=x`$.

```math
f(a,B,C)=L(a)+T L(B)+T^2 L(C),\quad D=L(b)-T L(c),\quad P=b^3-uc^3,
\qquad K=ac-gb^2,\quad V=ab-ug c^2.
```

[Slots.lean](lean/Slots.lean) 证明 / proves

```math
f(a,B,C)'=L(B)-T L(C),\quad L(c)f(a,gb,gc)=L(K)+L(g)D^2,\quad cV-gP=bK,
```

```math
P'=-c^3,\qquad P=(ub^3+u^2c^3)',\qquad
\mathrm{IsCoprime}(b,c)\Rightarrow \mathrm{IsCoprime}(P,P')\Rightarrow \mathrm{Squarefree}(P).
```

对 $`s=H-mn`$，按上式记各多项式的槽位为 $`(A_i,B_i,C_i)`$，$`P_i=B_i^3-uC_i^3`$。`bilinearSlots` 展开乘积，`separableSlots` 给出下式。 / For $`s=H-mn`$, write the slots of each polynomial as $`(A_i,B_i,C_i)`$ and put $`P_i=B_i^3-uC_i^3`$. `bilinearSlots` expands the product and `separableSlots` gives

```math
P_s=P_H-A_m^3P_n-A_n^3P_m+u(B_m^3B_n^3-u^2 C_m^3C_n^3).
```

### 降维与符号 / Collapse and sign

[Collapse.lean](lean/Collapse.lean) 中 `resultantCollapse` 对任意 $`W`$ 成立。若环约化，`exactCollapse` 给出右端的实际次数形式。 / For arbitrary $`W`$, `resultantCollapse` holds. Over a reduced ring `exactCollapse` gives the second equality.

```math
\mathrm{Res}(L(W),D)=R_{\deg W,\deg D}(W,P)
  \quad\overset{\text{reduced}}{=}\quad\mathrm{Res}(W,P).
```

幂零元可使第二个次数下降。在 $`\mathbb F_3[\epsilon]/(\epsilon^2)`$ 取 $`W=2,b=\epsilon u,c=0`$，则 $`D=\epsilon T^3,P=0`$，按实际次数两端分别为 $`2^3=2`$ 和 $`2^0=1`$。 / Nilpotents can lower the second degree. With these data over the dual numbers the actual-degree values are $`2`$ and $`1`$, since `natDegree 0 = 0`.

[Symmetry.lean](lean/Symmetry.lean) 的 `symmetric` 假设系数环为特征 3 整环，$`M=n+1\ge1`$，$`g=1`$，$`a=u^M+A`$ 包含首项，$`\deg a=M`$，$`b,c`$ 非零、互素且次数均为 $`n`$，$`\deg V=2n+1`$，$`f=f(a,b,c)`$ 为 $`d=3M`$ 次首一多项式。 / `symmetric` assumes a characteristic-three domain, $`M=n+1\ge1`$, $`g=1`$, $`\deg a=M`$ with the leading term included in $`a=u^M+A`$, nonzero coprime $`b,c`$ of degree $`n`$, $`\deg V=2n+1`$ and monic $`f=f(a,b,c)`$ of degree $`d=3M`$.

```math
\mathrm{Res}(K,V)=\mathrm{Res}(c,b)(-1)^{d(d-1)/2}\mathrm{disc}(f).
```

`symmetricNegative` 在指数为奇数时给出负号，即 $`M\equiv1,2\pmod4`$。取 $`M=3,a=u^3,b=1-u^2,c=u^2`$，探针计算得 $`\mathrm{Res}(K,V)=2,\mathrm{Res}(c,b)=1,\mathrm{disc}(f)=2`$。 / `symmetricNegative` gives a minus sign for an odd exponent, equivalently $`M\equiv1,2\bmod4`$. The displayed $`M=3`$ example is an arithmetic check of the positive sign.

### 有限域求和 / Finite-field sums

[Cartier.lean](lean/Cartier.lean) 的 `memBox` 和 `cartierCounterexample` 核验全部九项。 / `memBox` and `cartierCounterexample` certify the complete nine-term counterexample.

```math
p=3,\ M=2,\ \alpha=0,\ P=1-u^4=(u^5+u)',\quad 4<6,\qquad
\sum_{\deg A<2}\mathrm{Res}(A,P)=1\in\mathbb F_3.
```

按 $`A=au+b`$ 排列，$`a=0,1,2`$ 三行依次为 $`(0,1,1),(1,0,0),(1,0,0)`$。若统一指定第一次数为 1，常数行要乘以 $`-1`$。原 Exp 3 只抽取首一 $`P`$。 / In order of $`b=0,1,2`$, the three rows for $`a=0,1,2`$ are shown above. Padding the first degree to one multiplies the constant row by $`-1`$. Exp 3 sampled only monic $`P`$.

[Vanishing.lean](lean/Vanishing.lean) 对任意素数 $`p`$、$`M\ge1`$、$`\alpha,P\in\mathbb F_p[u]`$（$`r=P.\mathrm{natDegree}`$）证明以下结论。 / For every prime $`p`$, $`M\ge1`$ and $`\alpha,P\in\mathbb F_p[u]`$ with $`r=P.\mathrm{natDegree}`$ the file proves the following.

* `cartierCoeff` 给出 $`P=Q'\Rightarrow [u^i]P=0`$ 当 $`p\mid i+1`$。`cartierOne` 给出 $`M=1,P=Q',r<p`$ 时任意平移的实际次数和为零。 / Exact derivatives have zero coefficient at every $`i`$ with $`p\mid i+1`$. For $`M=1,P=Q',r<p`$ the actual-degree sum vanishes for every shift.
* `vanishing` 对任意固定 $`m`$ 在 $`r<(p-1)M`$ 时给出 $`\sum_{\deg A<M}R_{m,r}(A+\alpha,P)=0`$，无需导数条件。可取 $`m=\max(M-1,\alpha.\mathrm{natDegree})`$。 / For fixed $`m`$, the displayed sum vanishes when $`r<(p-1)M`$ without a derivative hypothesis. The indicated maximum is a valid degree bound.
* `intervalSpec`、`intervalVanishing` 在同一次数界下给出按实际次数的有限集求和结论，附加条件为 $`M=1`$、$`\deg\alpha\ge M`$、$`(-1)^r\mathrm{lc}(P)=1`$ 三者之一。 / Under the same strict bound, the actual-degree sum over the full polynomial interval vanishes if $`M=1`$, $`\deg\alpha\ge M`$, or $`(-1)^r\mathrm{lc}(P)=1`$.

## 研究背景与证明方法 / Context and proof method

Route 2 的 Exp 1 与 Exp 3 提供有限样本。降维证明把系数提升到特征 3 多项式环，经分式域进入分裂域，在根上应用 Frobenius，再按指定次数专化。V 式由配方与 $`cV=P+bK`$ 分解结式，消去 $`\mathrm{lc}(c)\mathrm{Res}(c,b)^2`$。有限域证明对 Sylvester 行列式的每一列计次，至多 $`r`$ 列含求和变量，再应用 Mathlib 的 `MvPolynomial.sum_eval_eq_zero`。固定次数下 $`(p-1)M\le r<pM`$ 的一般导数猜想未在此证明。上述幂零元、$`M=3`$ 数值例和同余改写是说明性材料。

Route 2 experiments 1 and 3 provide finite samples. The collapse proof lifts coefficients to a polynomial ring in characteristic three, passes through its fraction field to a splitting field, applies Frobenius to the roots and specializes at fixed degrees. Completion and $`cV=P+bK`$ yield two resultant factorizations with common factor $`\mathrm{lc}(c)\mathrm{Res}(c,b)^2`$. At most $`r`$ Sylvester columns involve summation variables, so the finite-field proof uses Mathlib's `MvPolynomial.sum_eval_eq_zero`. The fixed-degree exact-derivative conjecture for $`(p-1)M\le r<pM`$ remains unproved here. The nilpotent and $`M=3`$ examples and the congruence reformulation are explanatory.

## 构建与核验 / Build and verification

在远端 Linux 的本工具目录运行。 / Run from this directory on remote Linux.

```bash
cd lean
lake update
lake exe cache get
lake env bash -ec 'for m in Slots Collapse Symmetry Cartier Vanishing VerifyAll; do
  LEAN_PATH=".:$LEAN_PATH" lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done'
```

`moark` 直接使用 Lean 4.36.0 与 Mathlib v4.36.0 缓存（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），按以上顺序编译，零警告、零错误。[VerifyAll](lean/VerifyAll.lean) 审计 41 条定理和 14 个定义或缩写。 / On `moark` direct compilation in this order used the cached versions above with zero warnings and errors. The audit covers 41 theorems and 14 definitions or abbreviations.

<details>
<summary>逐条公理输出 / Exact #print axioms output</summary>

```text
'Slot.lift3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.form' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.D' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.P' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.V' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.syzygy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.bilinearSlots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.derivativeLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.derivativeForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.derivativeP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.exactP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.coprimeP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.separableSlots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.squarefreeP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.mapTwist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.splitCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.domainCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.twistD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.resultantCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.exactCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.factorK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.factorP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.factorV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.factorForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.symmetricNegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.F' does not depend on any axioms
'Slot.line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.testP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.lineInjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.memBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.testDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.testExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.lineValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.cartierCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.cartierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.familyDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.resultantDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.shortDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.actualVanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.cartierOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.shortCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.intervalSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.intervalVanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## 提交与贡献 / Contributions and milestones

2026-12-13 · OurGoldbachProofs · 形式化降维，修正判别式符号，核验消失界与反例。无历史优先权声明。 / Formalized the collapse, corrected the discriminant sign and verified the vanishing bound and counterexample. No claim of historical priority.

## 论文、引用与许可证 / Paper, citation, and license

轻量 Lean 工具，无单独论文。请引用组织、目录、提交与定理名。 / Lightweight Lean tool without a separate paper. Cite OurGoldbachProofs, the directory, commit and theorem name. [Apache-2.0](../../LICENSE).
