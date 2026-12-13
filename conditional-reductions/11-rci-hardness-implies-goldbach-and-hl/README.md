# 粗糙合数不可区分性与 Goldbach、孪生素数及 Hardy–Littlewood 渐近公式 / Rough-composite indistinguishability implies Goldbach, twin primes, and Hardy–Littlewood asymptotics

## 主要结果 / Main results

**条件归约。** Lean 证明从给定筛界和特定测试的区分优势界推出素数对结论。粗糙合数不可区分性（RCI）与实际筛界作为显式类型假设输入。 / **Conditional reductions.** Lean derives prime-pair conclusions from supplied sieve bounds and advantage bounds for specific tests. Rough-composite indistinguishability (RCI) and the concrete sieve estimates are supplied as explicit typed hypotheses.

### 命中数守恒 / Conservation of hits (B1)

[FiniteEnsemble](lean/FiniteEnsemble.lean) 与 [ConservationBridge](lean/ConservationBridge.lean) 取有限集 $`D_1=P\sqcup C_1`$ 及非空 $`C_1,D_0`$。对可判定测试 $`A`$，记 $`N(S)`$ 为命中数，$`p(S)=N(S)/\lvert S\rvert`$。 / Take finite sets $`D_1=P\sqcup C_1`$ with $`C_1,D_0`$ nonempty. For a decidable test $`A`$, let $`N(S)`$ count hits and $`p(S)=N(S)/\lvert S\rvert`$. Write

```math
d=\lvert p(C_1)-p(D_0)\rvert,\qquad L\le N(D_1),\qquad N(D_0)\le U,\qquad
g=L/\lvert C_1\rvert-U/\lvert D_0\rvert.
```

若 $`N(P)=0`$，则 $`d\ge p(C_1)-p(D_0)\ge g`$。故 $`d<g`$ 给出 $`P`$ 中的命中见证。若 $`p(D_0)\le u`$ 且 $`d\le\varepsilon`$，则 $`N(P)\ge L-\lvert C_1\rvert(u+\varepsilon)`$。加权版以命中权重与总权重代替计数，要求两分母为正且 $`P`$ 上权重非负。 / If $`N(P)=0`$, then $`d\ge p(C_1)-p(D_0)\ge g`$. Thus $`d<g`$ yields a hit in $`P`$. If $`p(D_0)\le u`$ and $`d\le\varepsilon`$, then $`N(P)\ge L-\lvert C_1\rvert(u+\varepsilon)`$. The weighted version uses hit mass and total mass with positive denominators and nonnegative weights on $`P`$.

给定 $`t>0`$，下表各行**假设** $`L/\lvert C_1\rvert\ge r_1t`$、$`U/\lvert D_0\rvert\le r_0t`$（Selberg 行用权重）。Lean 用精确有理数验证 $`d<ct`$ 足够。 / For $`t>0`$ each row **assumes** $`L/\lvert C_1\rvert\ge r_1t`$ and $`U/\lvert D_0\rvert\le r_0t`$ (weighted for Selberg). Lean verifies with exact rationals that $`d<ct`$ suffices.

| Wave 6A §2.2 场景 / Regime | $`r_1`$ | $`r_0`$ | $`r_1-r_0`$ | $`c`$ |
| --- | ---: | ---: | ---: | ---: |
| BV $`1/2`$ | 1.26065 | 1.00008 | 0.26057 | 0.2605 |
| BFI $`4/7`$ | 1.31908 | 1.00001 | 0.31907 | 0.3190 |
| Lichtman · Goldbach | 1.31530 | 1.00008 | 0.31522 | 0.3152 |
| Pascadi · Twin | 1.34453 | 1.00001 | 0.34452 | 0.3445 |
| Selberg · BV $`1/2`$ | 1.32626 | 1 | 0.32626 | 0.3262 |
| 条件 EH 半素数 / Conditional EH semiprimes | 2 | 1 | 1 | 1 |

差值直接由表内输入相减。报告的舍入值本身不能保证所需方向的界。 / Differences use the displayed inputs. Rounding in the report alone does not certify one-sided bounds.

若 $`C_1`$ 是有限个非空不交层的非空并，则整体优势至多为最大分层优势。可按素因子个数分层。 / For a nonempty finite disjoint union of nonempty shells, the overall advantage is at most the largest shell advantage. The shells may group numbers by prime factor count.

### 素数测试 / Prime tests (B1-Uniform)

对给定 $`H`$，若 $`P`$ 中元素均为小于 $`H`$ 的素数，测试 $`m<H`$ 且 $`H-m`$ 为素数满足 B1 的筛界和严格优势界，则存在素数 $`p+q=H`$。对固定 $`a,b\in\mathbb N`$，测试 $`am+b`$ 是否为素数不读取尺度或建议位。若 $`X_n\to\infty`$，每个 $`P_n`$ 只含不小于 $`X_n`$ 的素数，且无穷多 $`n`$ 同时满足 B1 的两类界，则有无限多个素数 $`p`$ 使 $`ap+b`$ 为素数。 / For a given $`H`$, assume all of $`P`$ consists of primes below $`H`$. B1 for the test $`m<H`$ with $`H-m`$ prime yields primes summing to $`H`$. For fixed natural $`a,b`$, testing primality of $`am+b`$ reads no scale or advice. If $`X_n\to\infty`$, every $`P_n`$ consists of primes at least $`X_n`$, and both B1 bounds hold together infinitely often, infinitely many primes $`p`$ have $`ap+b`$ prime.

特例为 $`p+2,p+2h,2p+1`$。Polignac 这里指固定偶差素数对，不要求相邻。一般 Goldbach 测试依赖 $`H`$。 / Special cases are twins, fixed differences $`2h`$ and Sophie Germain primes. The Polignac statement does not require consecutive primes. The general Goldbach test depends on $`H`$.

### 双侧估计与族极限 / Two-sided estimates and family limit (B1-HL)

[FullHardyLittlewood](lean/FullHardyLittlewood.lean) 的 `HLTwoSidedData` 要求 $`M,M_0,K>0`$ 且 / requires positive $`M,M_0,K`$ and

```math
\lvert D_1\rvert=(K+1)M_0,\quad \lvert C_1\rvert=KM_0,\quad N(P)=\rho M,\quad t=M/M_0,
```

```math
\lvert N(D_1)-(K+1)M\rvert\le\varepsilon_1(K+1)M,\qquad \lvert p(D_0)-t\rvert\le\varepsilon_0t.
```

令 / Put $`e=\varepsilon_1(K+1)/K+\varepsilon_0`$. Then

```math
d\ge (\lvert 1-\rho\rvert/K-e)t,\qquad \lvert \rho-1\rvert\le K(d/t+e).
```

若两误差上界改为 $`E_1M,E_0t`$，则 $`\lvert \rho-1\rvert\le K(d/t+E_0)+E_1`$。若数据最终成立，$`0<K_n\le K_{\max}`$ 且 $`d_n/t_n,e_n\to0`$，则 $`\rho_n\to1`$。 / With errors bounded by $`E_1M,E_0t`$, the bound becomes $`K(d/t+E_0)+E_1`$. Eventual data with bounded positive $`K_n`$ and $`d_n/t_n,e_n\to0`$ imply $`\rho_n\to1`$.

族版本共用 $`A_n,M_n,M_{0,n},\rho_n`$。对每个固定 $`s`$，假设上述数据最终成立，$`d_{s,n}/t_n\to0`$，$`e_{s,n}\le\delta_s+r_{s,n}`$ 最终成立且 $`r_{s,n}\to0`$。只要 $`K_s>0,\delta_s\ge0,K_s\delta_s\to0`$，先选 $`s`$ 再取 $`n`$ 即得 $`\rho_n\to1`$。将 $`M_n`$ 认作具体 Hardy–Littlewood 主项还需验证全部输入，包括精确基数等式。 / The family shares $`A_n,M_n,M_{0,n},\rho_n`$. For each fixed $`s`$, assume eventual data, $`d_{s,n}/t_n\to0`$ and eventually $`e_{s,n}\le\delta_s+r_{s,n}`$ with $`r_{s,n}\to0`$. For $`K_s>0,\delta_s\ge0,K_s\delta_s\to0`$, choosing $`s`$ before $`n`$ yields $`\rho_n\to1`$. Using a concrete Hardy–Littlewood main term for $`M_n`$ requires validating all inputs, including exact cardinalities.

### 奇偶偏差与反演 / Parity bias and inversion (B2)

[NoPAdversary](lean/NoPAdversary.lean) 记总权重为 $`W`$，设 $`W(C_1)>0`$，$`f\vert_P=-1`$。 / Write $`W`$ for total weight and assume $`W(C_1)>0`$ and $`f\vert_P=-1`$. Then

```math
\sum_{m\in D_1}w(m)(1+f(m))\ge(1-\delta)W(D_1)
\implies \mathbb E_{C_1,w}f\ge\frac{W(P)-\delta W(D_1)}{W(C_1)}.
```

素数占总权重四分之一或与合数等重时，下界分别为 $`(1-4\delta)/3`$ 和 $`1-2\delta`$。若对照期望绝对值至多 $`\varepsilon_0`$，则期望差绝对值的下界减去 $`\varepsilon_0`$。 / A quarter prime mass or equal prime and composite masses give floors $`(1-4\delta)/3`$ and $`1-2\delta`$. Subtract $`\varepsilon_0`$ for the absolute expectation gap if the control mean has magnitude at most $`\varepsilon_0`$.

对 $`\lambda(m)=(-1)^{\Omega(m)}`$，去掉素数后均值为 $`(\lvert D_1\rvert\mathbb E_{D_1}\lambda+\lvert P\rvert)/\lvert C_1\rvert`$。偶数 $`\Omega`$ 测试的优势恰为两个非空集合的均值差绝对值的一半。 / Removing primes gives the displayed composite mean for Liouville's function. Testing even multiplicity has advantage exactly half the absolute difference of the two nonempty ensembles' means.

两采样器值域不交时，任何有效原像唯一确定标签位。对均匀 `Fin N` 种子（$`N>0`$），验证失败时抛公平硬币，所得区分优势等于两侧平均反演成功率。 / Disjoint ranges force every valid preimage to recover the bit. With uniform seeds and a fair coin on failed verification, advantage equals average inversion success across both labels.

## 研究背景与证明方法 / Context and proof method

Wave 6A §§2–3 以最小素因子大于 $`X^{\alpha_1}`$ 的合数与最小素因子在 $`(X^{\alpha_0},X^{\alpha_{\rm mid}}]`$ 的合数作比较，$`0<\alpha_0<\alpha_{\rm mid}\le\alpha_1<1/2`$。形式化只使用有限集合、权重和下列接口。 / Wave 6A compares rough composites against a disjoint annulus defined by the least prime factor and the cutoffs above. The proofs use finite sets, weights and the following interfaces.

- `SieveSeparation` 的命中上下界、各行归一化界和 `HLTwoSidedData` 的双侧界是解析输入。报告以 Bombieri–Vinogradov (1965)、Jurkat–Richert (1965) 线性筛、Buchstab 迭代和 Bombieri–Friedlander–Iwaniec (1986) 为背景，非对称上界引用 [Lichtman (2023), Prop. 6.6](https://arxiv.org/abs/2309.08522) 与 [Pascadi (2025), Thm. 5.4](https://arxiv.org/abs/2505.00653)。 / The typed inputs are the resulting hit, rate and two-sided bounds. The report draws on these distribution results, the linear sieve and Buchstab iteration. Deriving the inputs from the cited works remains external. Elliott–Halberstam (EH) is conditional. 这些推导尚未形式化，EH 仅为条件场景。
- `BachKalaiSampler` 假设给定支持与精确有限采样律。`AKS` 假设素性判定正确且给定成本函数满足多项式界。Bach (1988)、Kalai (2003) 与 Agrawal–Kayal–Saxena (2004) 提供算法背景。 / The sampler assumes support and an exact finite law. The primality interface assumes correctness and a polynomial bound on a supplied cost function. Implementations, actual bit costs, rejection rates, truncation errors and cryptographic security are external. 未验证实现、真实位复杂度、拒绝率、截断误差或密码安全性。
- 对具有 $`\mathrm{UP}\cap\mathrm{coUP}`$ 全语言扩展的承诺问题，`RCI ∉ P ⇒ P ≠ UP ∩ coUP`。需要可高效核验的阈值和规范分解证书。此复杂度推论、RCI 困难性和单向函数存在性均未在这里证明。 / For a promise problem with a total extension in $`\mathrm{UP}\cap\mathrm{coUP}`$, hardness against P would separate P from that intersection. The intended argument needs efficiently checkable cutoffs and canonical factorization certificates. This complexity implication, RCI hardness and existence of one-way functions are outside the formalization.

`sharpness_counterexample` 与 `positive_witness_nonvacuous` 在 $`P=\{3\},C_1=\{9,15\},D_0=\{6,10\}`$ 上分别取接受集 $`\{9,6\}`$ 与 $`\{3,9\}`$。前者 $`d=g=0`$ 且无素数命中，后者 $`g=1/2`$ 且有一次素数命中。 / The two finite tests above exhibit zero advantage at a zero gap with no prime hit, and a positive gap with one prime hit, respectively.

## 构建与核验 / Build and verification

在远端 Linux 的工具目录运行。 / Run from this tool directory on remote Linux.

```bash
cd lean
lake update
lake exe cache get
lake env bash -ec 'for m in FiniteEnsemble ConservationBridge FullHardyLittlewood NoPAdversary RciGoldbach VerifyAll; do
  LEAN_PATH=".:$LEAN_PATH" timeout 180 lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done'
```

`moark` 在 `/data/lean-work/rci-tool11/` 使用 Lean 4.36.0 与 Mathlib v4.36.0 缓存（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），按上列顺序直接编译，零错误、零警告。[VerifyAll](lean/VerifyAll.lean) 审计 56 条定理、22 个定义或缩写、4 个结构及 28 个字段投影。 / Direct compilation with the pinned toolchain and cached Mathlib on `moark` produced zero errors and warnings. The 110 checks cover 56 theorems, 22 definitions or abbreviations, four structures and 28 field projections.

<details>
<summary>逐条公理输出 / Exact #print axioms output</summary>

```text
'RciGoldbach.hits' depends on axioms: [propext, Quot.sound]
'RciGoldbach.prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.uExpect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.totalWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wExpect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wHits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wAdv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.prob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.prob_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.prob_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.adv_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hits_disjUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wHits_disjUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.totalWeight_disjUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wSum_disjUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hits_eq_of_prime_absence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wHits_eq_of_prime_absence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.wSum_eq_of_zero_on_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation.disj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation.hC₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation.hD₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation.hLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.SieveSeparation.hUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.prime_absence_advantage_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.rci_hardness_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.weighted_rci_hardness_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.rci_implies_hits_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.scaled_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.bv_half_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.bfi_four_sevenths_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.lichtman_goldbach_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.pascadi_twin_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.eh_semiprime_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.selberg_bv_rci_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.multi_prime_hybrid_adv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.multi_prime_hybrid_implies_prime_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.linearShiftTester' depends on axioms: [propext]
'RciGoldbach.twinTester' depends on axioms: [propext]
'RciGoldbach.polignacTester' depends on axioms: [propext]
'RciGoldbach.sophieGermainTester' depends on axioms: [propext]
'RciGoldbach.goldbachTester' depends on axioms: [propext]
'RciGoldbach.rci_implies_goldbach_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.infinitely_often_rci_implies_infinite_shifted_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RciGoldbach.infinitely_often_rci_implies_twin_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.infinitely_often_rci_implies_polignac' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.infinitely_often_rci_implies_sophie_germain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hlErr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.disj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hC₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hD₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hM' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hM₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hK₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hCardD₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hCardC₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hPrimeHits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hLowerD₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hUpperD₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hLowerD₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.HLTwoSidedData.hUpperD₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hl_additive_error_lock' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hl_rho_lock' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hl_adv_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.hl_tendsto_one_of_bounded_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.family_rci_implies_hl_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_expectation_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_selberg_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_selberg_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_eh_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_eh_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.no_p_adversary_distinguishing_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.liouvilleReal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.evenOmegaTester' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.liouvilleReal_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.liouvilleReal_abs_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.liouville_composite_expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.liouville_parity_bias_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.prob_evenOmega_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.evenOmega_adv_eq_half_liouville_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.disjoint_sampler_inverter_recovers_bit' depends on axioms: [propext]
'RciGoldbach.validInverse' does not depend on any axioms
'RciGoldbach.inversionSuccess' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.inverterTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.seedMean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.disjoint_sampler_inverter_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.sharpness_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.positive_witness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.BachKalaiSampler' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.BachKalaiSampler.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.BachKalaiSampler.seeds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.BachKalaiSampler.support' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.BachKalaiSampler.law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.sampled_inverter_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RciGoldbach.AKS' does not depend on any axioms
'RciGoldbach.AKS.test' does not depend on any axioms
'RciGoldbach.AKS.correct' depends on axioms: [propext]
'RciGoldbach.AKS.cost' does not depend on any axioms
'RciGoldbach.AKS.degree' does not depend on any axioms
'RciGoldbach.AKS.factor' does not depend on any axioms
'RciGoldbach.AKS.bound' depends on axioms: [propext]
'RciGoldbach.aks_linear_shift' depends on axioms: [propext]
```

</details>

## 提交与贡献 / Contributions and milestones

2026-12-13 · OurGoldbachProofs · 形式化命中守恒归约、族极限、奇偶偏差和反演优势。无历史优先权声明。 / Formalized the conservation reductions, family limit, parity bias and inversion advantage. No claim of historical priority.

## 论文、引用与许可证 / Paper, citation, and license

轻量 Lean 工具，无单独论文。请引用组织、目录、提交与定理名。 / Lightweight Lean tool without a separate paper. Cite OurGoldbachProofs, the directory, commit and theorem name. [Apache-2.0](../../LICENSE).
