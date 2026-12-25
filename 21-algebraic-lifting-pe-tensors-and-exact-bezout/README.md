# 代数提升、奇特征 $`p^e`$-张量刚性与精确 Bézout 界 / Algebraic Lifting, Odd-Characteristic $`p^e`$-Tensor Rigidity, and Exact Bézout Bounds

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 轻量化 Lean 工具（L）/ Lightweight Lean Tool (L) · Lean 4.36.0 八库联合形式化：386 文件 / 45,292 行 / 2,294 条显式定理（`AlgebraicLifting` 177 文件 / 1,473 条公开定理，6/6 内核验收 77,500 decls） / Unified eight-library Lean 4.36.0 formalization: 386 files, 45,292 lines, 2,294 explicit theorems/lemmas (`AlgebraicLifting`: 177 files, 1,473 public theorems, 6/6 kernels ACCEPTED on 77,500 decls)**

[Lean 4.36.0 三库入口 / Lean libraries](lean/) · [验证日志 / Verification log](scripts/lean_verify.log) · [工程配置 / Lakefile](lakefile.toml)

本轻量化 Lean 4.36.0 工具包汇总三组相互衔接的纯代数与有限域计数定理（均仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`，零 `sorry`、零 `admit`、零 `native_decide`、零 `Float`、零自定义 `axiom`）：（I）**特征二低秩更新、最大秩转移与任意有向图 $`W \in M_k(\mathbb{F}_2)`$ 的零输入二元下降**（`Char2Transfer`，44 文件 / 5,374 行 / 249 条定理与引理）；（II）**奇特征 $`p^e`$-张量对角消去、Cramer Jacobian 与低秩点刚性**（`OddCharPTensors`，10 文件 / 1,105 行 / 49 条定理与引理）；以及（III）**无概形、任意特征光滑公共零点精确 Bézout 界 $`\#Z_{\mathrm{sm}}(K) \le \prod_i D_i`$ 及其加权、分块、过定、Frobenius 与模环面推广**（`ExactBezout`，11 文件 / 1,176 行 / 42 条定理与引理）。后续同一专题的推广与完整论文将原地追加至本目录。

This lightweight Lean 4.36.0 tool package collects three connected libraries of pure algebraic lifting, rigidity, and finite-field counting theorems (depending solely on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, `admit`, `native_decide`, `Float`, or custom `axiom`): **(I)** characteristic-2 low-rank updates, binary max-rank transfer, and zero-input binary descent for arbitrary directed $`W \in M_k(\mathbb{F}_2)`$ (`Char2Transfer`, 44 files / 5,374 lines / 249 theorems and lemmas); **(II)** odd-characteristic $`p^e`$-tensor diagonal cancellation, Cramer Jacobian bounds, and low-rank rigidity (`OddCharPTensors`, 10 files / 1,105 lines / 49 theorems and lemmas); and **(III)** scheme-free, characteristic-free exact Bézout bounds $`\#Z_{\mathrm{sm}}(K) \le \prod_i D_i`$ together with weighted, triangular-block, overdetermined, Frobenius, and modular-torus extensions (`ExactBezout`, 11 files / 1,176 lines / 42 theorems and lemmas). Future extensions and full write-ups on this topic will be consolidated in place in this folder.

## 主要结果 / Main results

| 子库 / Library | 文件 / 行数 / Files / Lines | 核心 Lean 4.36.0 定理 / Core Verified Theorems |
| --- | --- | --- |
| [`Char2Transfer`](lean/Char2Transfer.lean) | 44 / 5,374 | 零输入 `Universal.Frequency.universalBinary_closed`（同时消解 `uniformPointCount_proved` 与 `uniformFourier_proved`）；任意有向 $`W \in M_k(\mathbb{F}_2)`$ 投影版与各向同性推广；特征二对称低秩更新 $`L_B(z) = zB + (z + z^2)dd^t`$ 的二元最大秩转移（定理 A）与对角秩刚性 / Zero-input `universalBinary_closed` (discharging both `uniformPointCount_proved` and `uniformFourier_proved`), arbitrary directed $`W \in M_k(\mathbb{F}_2)`$ projections and isotropic generalizations, binary max-rank transfer for char-2 symmetric updates $`L_B(z) = zB + (z + z^2)dd^t`$ (Theorem A), and diagonal rank rigidity |
| [`OddCharPTensors`](lean/OddCharPTensors.lean) | 10 / 1,105 | 奇特征 $`p^e`$-张量展平与对角消去（`OddTensor.flattenLaw`, `cyclicDiag`, `symmetricDiag`, `multinomial_dvd`）、Cramer Jacobian 与逐图光滑纤维界（`OddTensor.jacobian`, `chartBound`, `fixedChart`, `smoothFiberBound`）、Hermitian 与非 $`p`$ 特征反例边界（`hermitianRank`, `hermitianDiag`, `averageDiag`） / Odd-char $`p^e`$-tensor flattening and diagonal cancellation (`flattenLaw`, `cyclicDiag`, `symmetricDiag`, `multinomial_dvd`), Cramer Jacobian and chart bounds (`jacobian`, `chartBound`, `fixedChart`, `smoothFiberBound`), and Hermitian / char-$`\neq p`$ boundary theorems (`hermitianRank`, `hermitianDiag`, `averageDiag`) |
| [`ExactBezout`](lean/ExactBezout.lean) | 16 / 1,706 | 任意域光滑公共零点精确 Bézout 界 `exactBezout`（$`\#Z_{\mathrm{sm}}(K) \le \prod_i D_i`$）、加权/分块/过定/Frobenius/模环面界，以及**环面频谱亏格与覆盖扩充**（`Fourier`, `Cosets`, `Cover`, `Echelon`, `ToricSpectrum`：`modularBlock`, `blockPivot`, `preserveBlocks`, `parseval`, `peak`, `energy`, `hitsIdentity`, `assembleSpectrum`, `modularSpectrum`, `covering`, `maxBound`；5/5 `leanchecker -v` 通过，[log](scripts/toric_verify.log)） / Exact characteristic-free smooth-zero Bézout bound `exactBezout` ($`\#Z_{\mathrm{sm}}(K) \le \prod_i D_i`$), weighted/block/overdetermined/Frobenius/modular-torus bounds, plus **toric spectral deficit & covering extensions** (`Fourier`, `Cosets`, `Cover`, `Echelon`, `ToricSpectrum`; 5/5 `leanchecker -v` passed, [log](scripts/toric_verify.log)) |
| [`NumberFieldTwoTorsion`](lean/NumberFieldTwoTorsion.lean) | 5 / 444 | 数域全二扭短素数理想扭转移引理（`Reciprocity`, `Minors`, `ClassGroup`, `Dyadic`；直接依赖 `Char2Transfer.Transfer.AllGraphs`，4/4 `leanchecker -v` 通过，[log](scripts/nftwotorsion_verify.log)）：2-进外平方判据、宽类群精确 `-2` 步降维与全实域奇窄类数任意 $`k`$ 转移核心 / Number-field full-2-torsion short prime-ideal twist transfer lemmas (`Reciprocity`, `Minors`, `ClassGroup`, `Dyadic`; built directly on `Char2Transfer.Transfer.AllGraphs`, 4/4 `leanchecker -v` passed, [log](scripts/nftwotorsion_verify.log)): 2-adic exterior-square criterion, exact wide-class-group `-2` step, and arbitrary-$`k`$ totally-real transfer core |
| [`Char2Symplectic`](lean/Char2Symplectic/Results.lean) | 68 / 8,389 | **六内核验收**（68/68 `leanchecker -v`，**6/6 独立内核 ACCEPTED**，[log](scripts/char2symp_verify.log)）：偶特征 $`\mathbb{F}_{2^e}`$ 秩 $`\le q`$ 最大秩转移（`EvenMaxRank`）、高维有向辛关系下降与尖锐边界（`DirectedSelection`, `Relations`, `Boundary`）、临界 $`r = q`$ Hall 型充要判据（`Robust`）、成对 Pauli 稳定子码满秩（`Stabilizer`）、全部 5 条基点无关曲线不可能性定理（`BinaryTrace`, `SymmetricExtra`, `OddSymmetric`, `Alternating`, `Hermitian`, `Impossibility`）以及特征 $`p`$ 与特征 2 边界刚性（`CharPRigidity`, `BorderedRigidity`） / **6-kernel verified** (68/68 `leanchecker -v`, **6/6 independent kernels ACCEPTED**, [log](scripts/char2symp_verify.log)): even-char $`\mathbb{F}_{2^e}`$ rank-$`\le q`$ max-rank transfer (`EvenMaxRank`), higher-dim directed symplectic descent & sharp boundaries (`DirectedSelection`, `Relations`, `Boundary`), critical $`r = q`$ Hall iff (`Robust`), paired Pauli stabilizer codes (`Stabilizer`), all 5 base-point-independent curve impossibilities, and char-$`p`$/char-2 bordered rigidity |
| [`AlgebraicLifting`](lean/AlgebraicLifting.lean) | 129 / 15,274 | **旗舰六内核验收**（129/129 `leanchecker -v`，**6/6 独立内核 ACCEPTED** 67,025 decls，[build log](scripts/algebraic_lifting_verify.log) · [6-kernel log](scripts/algebraic_lifting_6kernel.log)）：**811 条显式定理 / 1,113 条独立公开定理**，零外部假设完整消解 `Core.gridDegreeBound`（允许奇异轨迹）、精确 Cramer–Bézout 与无条件张量密度（`((r+1)D)^{n-r}q^r`、`affineDensityZero`、$`r=1`$ 精确 $`1+n(q-1)`$）、完整 Sylow-$`p`$ 可迁充要判据与多项式无进位、全部 4 类奇特征全背景行列式提升分类与非交换有限 $`p`$-群代数、特征 2 统一与 $`3^s`$ 常数压缩、无取整加权界双证（`JetIndependence` + `LatticeSimplex`）、陪集频谱、$`q^{er}`$ 取等族与纯内核 $`\mathbb{F}_{64}`$ 证书（$`7396/3868 \to 36, 32`$，能量 $`128 = 32 \cdot 4`$） / **Flagship 6-kernel verified** (129/129 `leanchecker -v`, **6/6 independent kernels ACCEPTED** on 67,025 decls): **811 explicit / 1,113 unique public theorems**, axiom-free `Core.gridDegreeBound`, exact Cramer–Bézout & tensor density, full Sylow-$`p`$ iff & multinomial no-carry, all 4 odd-$`p`$ determinant lift classifications & finite $`p`$-group algebra, char-2 unification & $`3^s`$ compression, unrounded weighted bound (2 proofs), coset spectrum, $`q^{er}`$ equality family, & pure-kernel $`\mathbb{F}_{64}`$ certificate |

### 1. 特征二低秩更新与二元最大秩转移 / Characteristic-2 low-rank updates and binary max-rank transfer

对特征二域上的对称更新 $`T(z) = M_0 + \sum_{i=1}^k L_{B_i}(z_i)`$，其中 $`L_B(z) = zB + (z + z^2)dd^t`$、$`d = \mathrm{diag}(B)`$，每个主子式满足二元插值恒等式

```math
\det T[P, P](z)
= \sum_{b \in \mathbb{F}_2^k} \det T[P, P](b)
  \prod_{b_i = 1} z_i^2 \prod_{b_i = 0} (1 + z_i^2),
```

从而泛型秩等于二元端点的最大秩；在此基础上，`Char2Transfer` 给出零输入的 `Universal.Frequency.universalBinary_closed` 以及对任意有向 $`W \in M_k(\mathbb{F}_2)`$ 的转移与各向同性推广。

For symmetric updates $`T(z) = M_0 + \sum_{i=1}^k L_{B_i}(z_i)`$ over a field of characteristic 2 with $`L_B(z) = zB + (z + z^2)dd^t`$ and $`d = \mathrm{diag}(B)`$, every principal minor satisfies the binary interpolation identity above, so the generic rank equals the maximum rank over $`b \in \mathbb{F}_2^k`$. Building on this identity, `Char2Transfer` proves the zero-input theorem `Universal.Frequency.universalBinary_closed` together with transfer and isotropic generalizations for arbitrary directed $`W \in M_k(\mathbb{F}_2)`$.

### 2. 奇特征 $`p^e`$-张量对角消去与低秩刚性 / Odd-characteristic $`p^e`$-tensor diagonal cancellation and low-rank rigidity

在奇特征 $`p`$ 下，对于满足 $`G`$-轨道大小均被 $`p`$ 整除（如 $`G`$ 的 Sylow $`p`$ 子群在位置上可迁）的张量族 $`T(t) = \mathrm{diag}_d(t) + S(t)`$，`OddCharPTensors` 形式化了混合轨道对角消去律、多项式系数整除判据、Cramer Jacobian 局部光滑性（$`\det\mathrm{Jac} = \Delta^{d(n-s)}`$）以及相应的逐图有限点数界，同时形式化了 Hermitian 与迹扭曲反例边界。

In odd characteristic $`p`$, for tensor families $`T(t) = \mathrm{diag}_d(t) + S(t)`$ whose mixed $`G`$-orbit sizes are divisible by $`p`$ (for example, when a Sylow $`p`$-subgroup of $`G`$ acts transitively on positions), `OddCharPTensors` formalizes mixed-orbit diagonal cancellation, multinomial divisibility, Cramer Jacobian smoothness ($`\det\mathrm{Jac} = \Delta^{d(n-s)}`$ on each chart), and the resulting finite-field point bounds, alongside Hermitian and trace-twisted boundary theorems.

### 3. 任意特征精确 Bézout 界与模环面刚性 / Characteristic-free exact Bézout bounds and modular-torus rigidity

在**任意域** $`K`$ 上，对满足 $`\deg f_i \le D_i`$ 的多项式方程组，不要求其余零点孤立，亦不要求最高次部分无公共零点，`ExactBezout` 给出所有满秩（光滑）公共零点的有限性与精确行次数积上界

```math
\#Z_{\mathrm{sm}}(K) \le \prod_i D_i,
```

并形式化了正整数加权界 $`\deg_w f_i \le w_i d_i \implies \#Z_{\mathrm{sm}}(K) \le \prod_i d_i`$、三角分块界、过定线性组合选择界、$`\mathbb{F}_Q`$ 自由维数界 $`Q^r \prod_i D_i`$、Frobenius 纤维界以及环面拉回 $`x = zT(y)`$ 下的平移平均与等号刚性界 $`|Z| \le D`$。

Over **any field** $`K`$, for a polynomial system with $`\deg f_i \le D_i`$—requiring neither isolation of singular zeros nor absence of common zeros at infinity—`ExactBezout` proves finiteness of all full-rank (smooth) common zeros and the exact row-degree product bound $`\#Z_{\mathrm{sm}}(K) \le \prod_i D_i`$. It further formalizes positive-weight bounds ($`\deg_w f_i \le w_i d_i \implies \#Z_{\mathrm{sm}}(K) \le \prod_i d_i`$), triangular-block bounds, overdetermined linear-combination selection bounds, the $`\mathbb{F}_Q`$ free-dimension bound $`Q^r \prod_i D_i`$, Frobenius fiber bounds, and modular-torus pullback rigidity $`|Z| \le D`$.

## 研究背景与证明方法 / Context and proof method

三组库围绕同一个基础工具链展开：特征二与奇特征的低秩更新 / 张量族先经局部 Cramer 消元与轨道消去化为带满秩 Jacobian 的多项式纤维系统；而 `ExactBezout` 通过形式参数扰动 $`f_i + t X_i^{d_i} = 0`$ 在求值对偶空间中消去盒内单项式，导出乘 $`t`$ 封闭的有限维向量空间并直接阻断多余零点，无需依赖概形论或 Gröbner 基。`Char2Transfer`、`OddCharPTensors` 与 `ExactBezout` 均以独立命名空间收拢于同一 Lean 4.36.0 工程中，所有主定理无外部公理假设。

The three libraries share a unified algebraic mechanism: low-rank updates and tensor families in characteristic 2 and odd characteristic $`p`$ are reduced via Cramer elimination and orbit cancellation to polynomial fiber systems with invertible Jacobian, while `ExactBezout` perturbs $`f_i + t X_i^{d_i} = 0`$ and eliminates boxed monomials in the evaluation dual space to obtain a finite-dimensional $`t`$-invariant vector space—avoiding schemes and Gröbner bases entirely. `Char2Transfer`, `OddCharPTensors`, and `ExactBezout` coexist cleanly in a single Lean 4.36.0 package with no external axioms.

## 构建与核验 / Build and verification

依赖环境已固定在 `lean-toolchain`（`leanprover/lean4:v4.36.0`）与 `lake-manifest.json`（Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。所有三个库均开启 `autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false` 与 `warningAsError = true`。

Dependencies are pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`) and `lake-manifest.json` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). All three libraries enforce `autoImplicit = false`, `relaxedAutoImplicit = false`, `Elab.async = false`, and `warningAsError = true`.

```bash
cd 21-algebraic-lifting-pe-tensors-and-exact-bezout
lake build --no-ansi
```

完整构建日志与 `#print axioms` 输出归档于 [`scripts/lean_verify.log`](scripts/lean_verify.log)。所有导出定理均仅依赖 `[propext, Classical.choice, Quot.sound]`，源码静态检查（零 `sorry`、`admit`、`native_decide`、`Float`、自定义 `axiom`）通过。

The build output and `#print axioms` audit are recorded in [`scripts/lean_verify.log`](scripts/lean_verify.log). All exported theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`, and source hygiene passes with zero `sorry`, `admit`, `native_decide`, `Float`, or custom `axiom`.

## 提交与贡献 / Contributions and milestones

- **2026-12-26（初始轻量 Lean 占坑 / Initial lightweight Lean release）**：整合三套 Lean 4.36.0 形式化库——`Char2Transfer`（44 文件 / 5,374 行 / 249 条定理与引理）、`OddCharPTensors`（10 文件 / 1,105 行 / 49 条定理与引理）与 `ExactBezout`（11 文件 / 1,176 行 / 42 条定理与引理）——并完成统一构建、零公理核验与公开入库。
- **2026-12-26 (Initial lightweight Lean release)**: Unified three Lean 4.36.0 formalizations—`Char2Transfer` (44 files / 5,374 lines / 249 theorems and lemmas), `OddCharPTensors` (10 files / 1,105 lines / 49 theorems and lemmas), and `ExactBezout` (11 files / 1,176 lines / 42 theorems and lemmas)—under one package with unified compilation and zero-axiom audit.
- **2026-12-26（原地追加 `NumberFieldTwoTorsion` / In-place addition of `NumberFieldTwoTorsion`）**：直接在 `Char2Transfer.Transfer.AllGraphs` 之上新增 `NumberFieldTwoTorsion`（5 文件 / 444 行 / 20 条定理与引理，`warningAsError = true`，4/4 `leanchecker -v` 通过，[nftwotorsion_verify.log](scripts/nftwotorsion_verify.log)），将全仓 `#21` 扩展为 70 文件 / 8,099 行 / 360 条源码定理与引理。
- **2026-12-26（原地扩充 `ExactBezout` 环面频谱模块 / In-place expansion of `ExactBezout` toric spectrum）**：新增 `Fourier`, `Cosets`, `Cover`, `Echelon`, `ToricSpectrum`（5 文件 / 530 行 / 28 条新增定理，`warningAsError = true`，5/5 `leanchecker -v` 通过，[toric_verify.log](scripts/toric_verify.log)），将全仓 `#21` 扩展为 75 文件 / 8,629 行 / 388 条源码定理与引理。
- **2026-12-26（原地追加 6 内核 `Char2Symplectic` / In-place addition of 6-kernel `Char2Symplectic`）**：新增 `Char2Symplectic`（68 文件 / 8,389 行 / 372 条源码定理与引理，18,386 个构建任务零警告，68/68 `leanchecker -v`，**6/6 独立内核验收**，[char2symp_verify.log](scripts/char2symp_verify.log)），覆盖偶特征秩 $`\le q`$ 最大秩转移、有向辛下降、临界 $`r = q`$ Hall 型判据、Pauli 稳定子码与全部 5 条基点无关曲线不可能性定理；全仓 `#21` 现为 143 文件 / 17,018 行 / 760 条源码定理与引理。
- **2026-12-26（原地追加旗舰 6 内核 `AlgebraicLifting` / In-place addition of flagship 6-kernel `AlgebraicLifting`）**：新增 `AlgebraicLifting`（129 文件 / 15,274 行 / 811 条显式定理 / 1,113 条独立公开定理，18,508 个构建任务零警告，129/129 `leanchecker -v`，**6/6 独立内核验收 67,025 decls**，[algebraic_lifting_verify.log](scripts/algebraic_lifting_verify.log) · [algebraic_lifting_6kernel.log](scripts/algebraic_lifting_6kernel.log)）；保留全部既有 `NumberFieldTwoTorsion`、`ExactBezout.ToricSpectrum` 与 `Char2Symplectic`，全仓 `#21` 现为 **272 文件 / 32,292 行 / 1,571 条显式定理与引理**。
- **2026-12-26（原地追加 6 内核 `Char2Symplectic` 复杂性相变与加性稳定子模块 / In-place 6-kernel `Char2Symplectic` phase-transition & additive-stabilizer modules）**：新增 `Occurrences`, `Assembly`, `BooleanGrid`, `Triangle`, `Reductions`, `Forms`, `Cubic`, `Exchange`, `Readout`, `PhaseTransitionResults`（10 新文件 / 1,116 行 / 109 条定理与引理，`warningAsError = true`，16/16 `leanchecker -v` PASS，192/192 标准公理，**6/6 独立内核验收 26,744 decls**，[phase_transitions_verify.log](scripts/phase_transitions_verify.log)）：三条零间隙 `RP` vs `NP`-complete 相变（偶 $`q`$ 对称 $`r\le q`$ vs $`r=q+1`$、一般 $`r<q`$ vs $`r=q`$、交替 $`r<2q`$ vs $`r=2q`$）、全 $`\mathbb{F}_{2^e}`$（$`q\ge 4`$）秩-3 确定性 `P` 算法 `Cubic.{ranks,merge}`、任意 $`\mathbb{F}_2`$-加性稳定子码读出分类 `Readout.*` 与单次 Laurent 扰动将 `CharPRigidity` 降至 $`\max(1,(r+1)D)^{n-r}`$；全仓 `#21` 现为 **282 文件 / 33,408 行 / 1,680 条显式定理与引理**。
- **2026-12-26（原地升级旗舰 6 内核 `AlgebraicLifting` v2：新增 48 文件 `MixedVolume` / In-place upgrade of flagship 6-kernel `AlgebraicLifting` v2 with 48-file `MixedVolume`）**：新增 `AlgebraicLifting/MixedVolume/`（48 新文件 / 5,253 行 / 292 条新增显式定理 / 360 条新增公开定理，`AlgebraicLifting` 共 **177 文件 / 20,460 行 / 1,103 条显式 / 1,473 条公开定理**，177/177 `leanchecker -v` PASS，1,473/1,473 标准公理，**6/6 独立内核验收 `mixed.ndjson` 66,317 decls 及 `all.ndjson` 77,500 decls**，[构建日志](scripts/mixed_volume_verify.log) · [6 内核 mixed 日志](scripts/mixed_volume_6kernel_mixed.log) · [6 内核 all 日志](scripts/mixed_volume_6kernel_all.log)）：零概型、零环面几何、零额外公理证得**特征无关 BKK 混合体积与 Kushnirenko**（`torusBKK`, `laurentBKK`, `affineBKK`, `kushnirenko`）、**多重齐次与多射影 Bézout**（`multihomBezout`, `projectiveBezout`）、**孤立奇点重数 Bézout**（`weightedMultiplicityBezout`, `multiplicityBezout`）与**模环面 BKK**（`modularTorusBKK`, `mixedVolume_field64 = 3868`）；全仓 `#21` 现为 **330 文件 / 38,661 行 / 1,972 条显式定理与引理**。
- **2026-12-26（原地追加 `NumberFieldTwoTorsionV2` / In-place addition of `NumberFieldTwoTorsionV2`）**：新增 `NumberFieldTwoTorsionV2/{Menus,Narrow,Projection,Simultaneous,Single,Vertical}`（6 新文件 / 630 行 / 48 条新定理与引理，直接构建于既有 `NumberFieldTwoTorsion` + `Char2Transfer`，`warningAsError = true`，46/46 `leanchecker -v` PASS，365/365 标准公理，[日志](scripts/nftwotorsion_v2_verify.log)）：实二次 PID $`\max_E \mu(E) = c := \dim \mathrm{Cl}_D^+(K)/2`$、全实四次 $`c=0, r=1<g=2`$ 反例、9 个虚二次 $`h=1`$ 域、奇窄类循环三次 $`m_{\max}=1`$ 同步壁垒与任意数域单二扭精确比例定理；全仓 `#21` 现为 **336 文件 / 39,291 行 / 2,020 条显式定理与引理**。
- **2026-12-26（原地追加 6 内核 `TensorRigidity` + `ModularTorus` / In-place addition of 6-kernel `TensorRigidity` + `ModularTorus`）**：新增 [`AuditIndex`](lean/AuditIndex.lean) 与 `TensorRigidity/`、`ModularTorus/`（50 文件 / 6,001 行 / 274 条命名证明，`warningAsError = true`，50/50 `leanchecker -v` PASS，274/274 标准公理，**6/6 独立内核分别验收完整 `sharp.ndjson`**，[日志](scripts/tensor_rigidity_verify.log)）：最优一维展平指数 **`L(q,r)=r`**（$`d=p^e`$ 一致，无条件 `Sharp.affine_bound`/`list_bound`）、精确 $`H_q(n,2)`$、4 阶任意切分维数 $`\le 4`$、循环 $`p=5,7`$ 切片秩 $`\le 4`$、最小/最大秩 NP-完全性与 `ModularTorus.{Remainder,Product}`；全仓 `#21` 现为 **386 文件 / 45,292 行 / 2,294 条显式定理与引理**。

## 论文、引用与许可证 / Paper, citation, and license

本目录当前为轻量化 Lean 4.36.0 工具包（`L` 级），自然语言论文（`paper/`）将在后续版本原地补充。引用时请标注仓库 `OurGoldbachProofs/anon-manuscript`、目录 `21-algebraic-lifting-pe-tensors-and-exact-bezout` 与对应提交哈希。许可证见仓库根目录 [`LICENSE`](../LICENSE)（Apache-2.0）。

This folder is currently published as a lightweight Lean 4.36.0 tool (`L`); the full natural-language paper (`paper/`) will be added in place in a subsequent update. Cite `OurGoldbachProofs/anon-manuscript`, folder `21-algebraic-lifting-pe-tensors-and-exact-bezout`, and the exact commit hash. Licensed under Apache-2.0; see [`LICENSE`](../LICENSE).
