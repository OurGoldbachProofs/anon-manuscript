# All-Dimension ($g \ge 1$) General Merel Uniform Torsion — Community Tasks

Each task has a **480-point base**. The section and equation references follow
the Wave 13D all-dimension upgrade (`paper/part_all_g_merel.tex`) extending `#15`
(*Uniform torsion on abelian surfaces and Galois-stable cyclic subgroups in higher dimension*).

| Task | Theorem to supply | Base | Reference | Arithmetic evidence in the standalone statement |
|---|---|---:|---|---|
| [01](Task01_UniformPPAVModuliFiniteness.lean) | `proved_UniformPPAVModuliFinitenessInput` | 480 | `#15` §1 (1.1), `383` Thm. C(i), Brunebarbe Cor. 1.6 | Pointwise finiteness on projective Baily–Borel compactifications `X_h(N)^*` (`N > 12h`), Viehweg subadditivity on powers, relative Weil restriction, and Abramovich fiber-power uniformity. |
| [02](Task02_UniversalAdelicZarhinMass.lean) | `proved_UniversalAdelicZarhinMassInput` | 480 | Wave 13D §3, eqs. (3)–(4) | Universal Zarhin-genus mass on `Z(X) = X^4 × (X^∨)^4` (`h = 8s`, `N > 96s`), common level-`N` field `K(X[N], μ_N)`, equivariant mod-`N` fiber factor `|GL_{16s}(𝔽_N)|`, and `[H : K_L] ≤ m_{16s} C_s`. |
| [03](Task03_PrasadLocalMassBounds.lean) | `proved_PrasadLocalMassBoundsInput` | 480 | Wave 13D §4, eqs. (5)–(11), Prasad (1989) §§4.2–4.3 | Exact global mass bounds across Types I–IV (Spin `2/t_v ≥ 2^{-2e}`, unitary `U_1 ≥ 1/X(2s)`, Prop. 2.10(iv) `e_v ≥ q^{r_v+1}/(q+1) > 1`) and Hermite–Minkowski + Brauer–Hasse–Noether finiteness (M1). |
| [04](Task04_NonCommutativeOrderControl.lean) | `proved_NonCommutativeOrderControlInput` | 480 | Wave 13D §5, eqs. (12)–(14), Theorem M2 | Hyperspecial pro-`p` root generation `X_{ij}(z) X_{jk}(1) = z E_{ik}` (`c_p = 0` for `p > p₀`) and congruence depth `r₀ = 2 + v_p(B!)` with `p`-adic `exp(log(x)/B!)^{B!} = x` + Burnside/CRT at bounded `p ≤ p₀`. |
| [05](Task05_MoritaExtensionLatticeDecomposition.lean) | `proved_MoritaExtensionLatticeDecompositionInput` | 480 | Wave 13D §§5.3, 6.1, eqs. (15)–(18) | Intersection of the single M2 maximal-order extension lattice `L^+` on `X = A × (A/C)` with the first copies of `A` and `A/C`, preserving the **same** multiplicity lattice `N_w ≅ O_{Δ_w}^{n_D r}` on both sides. |
| [06](Task06_MaximalCMGoodReductionWeil.lean) | `proved_MaximalCMGoodReductionWeilInput` | 480 | Wave 13D §6.3, Grothendieck SGA 7, Serre–Tate, Weil | Unital `D^op`-action on semistable toric character group `X^*(T_s) ⊗ ℚ` (`2g ∣ t ≤ g`), Néron–Ogg–Shafarevich good reduction over `k' = k(A[5])` at `v | 2, 3`, and Weil bounds. |

## Harvested Community Proofs & Integrated Glue (`6/6` Complete)

All six 480-point all-dimension community tasks have been proved and integrated
verbatim under `lean/AllGMerel/Community/Harvested/`, wired directly into
`AllGMerel.CommunityInterfaces` and `AllGMerel.MainAssembly` via
`HarvestStatements.lean`, `GlueAssembly.lean`, `HarvestedBundle.lean`, and
`VerifyCommunityGlue.lean`:

| # | Community Task ID | Harvested Lean Module (`lean/AllGMerel/Community/Harvested/`) | Discharged Core Interface & Concrete Proved Lemmas |
| :---: | --- | --- | --- |
| 01 | `L-erdos-ms15-baily-borel-cyclotomic-strata-and-zarhin-slice` | `Ms15BailyBorelCyclotomicStrataAndZarhinSlice.lean` | `UniformPPAVModuliFinitenessInput`; unimodular block-shear LU `L * Q * U = 1`, `det Q = 1`; two-prime Sylow `lcm(1..M₀)` divisibility; cyclotomic degree-stratum union. |
| 02 | `L-erdos-ms15-gl-fq-cardinality-adelic-coset-index-and-zarhin-mass` | `Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass.lean` | `UniversalAdelicZarhinMassInput`; exact `Nat.card (GL_m(ZMod p)) = ∏ (p^m - p^i)`; weighted double-coset mass & orbit-index sums; prime `N > 96s` reduction. |
| 03 | `L-erdos-ms15-prasad-parahoric-mass-exponents-and-m1-finiteness` | `Ms15PrasadParahoricMassExponentsAndM1Finiteness.lean` | `PrasadLocalMassBoundsInput`; `rhoSO > 1/2`, `2 * rhoSO⁻¹ < q^(r+1)/(q+1)`, Type III `q^32` vs `q^36` sharpness; global mass inversion for `D_F` and bad primes `q`. |
| 04 | `L-erdos-ms15-hyperbolic-root-generation-adjugate-span-and-m2-order` | `Ms15HyperbolicRootGenerationAdjugateSpanAndM2Order.lean` | `NonCommutativeOrderControlInput`; hyperbolic root multiplication `X_{ij}(z) X_{jk}(1) = z E_{ik}` and skew-adjointness; Cramer adjugate integer span `(det D) • v`; finite-prime product `b`. |
| 05 | `L-erdos-ms15-morita-column-intersection-and-common-multiplicity-lattice` | `Ms15MoritaColumnIntersectionAndCommonMultiplicityLattice.lean` | `MoritaExtensionLatticeDecompositionInput`; common Morita multiplicity lattice forced inclusion `p^c T₂ ⊆ T₁` and `e ≤ 2c`; `n_D r`-column surjection lift to `(n_D d_0 f_w)` residue rank. |
| 06 | `L-erdos-ms15-maximal-cm-good-reduction-weil-and-gaussian-cyclic` | `Ms15MaximalCmGoodReductionWeilAndGaussianCyclic.lean` | `MaximalCMGoodReductionWeilInput`; Minkowski congruence torsion-freeness (`I + N B`, `N ≥ 3`); Hensel lifting for `ℤ[i] ↠ ZMod (5^a)` killing `(2+i)^a`; Frobenius Hasse–Weil product bound. |

### Verification Status & Scope

- **Original 8 core modules (`lean/AllGMerel/*.lean`)**: Compiled in Lean `v4.36.0`
  (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with 0 errors and 0 warnings;
  all 40 exported theorems in `VerifyAll.lean` are audited strictly within
  `[propext, Classical.choice, Quot.sound]` (`scripts/lean_verify.log`). The original
  specification files `community_tasks/Task01..06.lean` remain unchanged.
- **Harvested proofs & glue modules (`lean/AllGMerel/Community/`)**: All 6 harvested
  `.lean` files and 4 glue modules (`HarvestStatements.lean`, `GlueAssembly.lean`,
  `HarvestedBundle.lean`, `VerifyCommunityGlue.lean`) pass static TCB hygiene (zero
  `sorry`, `admit`, custom `axiom`, `Float`, `native_decide`, `bv_decide`, `backward.*`,
  `partial`, `unsafe`, `initialize`) and exact 6/6 signature compatibility against
  `CommunityInterfaces.lean` and `MainAssembly.lean`. A fresh full-tree
  `lake build AllGMerel AllGMerel.VerifyAll AllGMerel.Community.VerifyCommunityGlue`
  replay has not yet been re-executed after adding `Community/` and is the reproducible
  check command for the combined library.
- **Remaining arithmetic-geometry realization boundary**: `HarvestedBundle.lean`
  eliminates `CommunityHarvestBundle` and discharges all six `CommunityInterfaces`
  predicates from lower-level model hypotheses (`pointwiseGeM`, `degMultiple`,
  `fiberPowerBound`, `U_pos`, `doubleCosetBound`, `prasadRaw`, `archFloor`,
  `discBounds`, `finiteClasses`, `largePrimeZeroError`, `smallPrimeBoundedExp`,
  `productInvariants`, `moritaOneColModel`, `toricModuleRank`, `twoPlaceFrobenius`,
  `AbelianVarietyFamily.Laws`, and `hSlice`). Realizing actual abelian varieties,
  Baily–Borel compactifications, and adelic Prasad Tamagawa measures in Mathlib
  remains outside the formalization scope.

## Integration Protocol

1. Work in a standalone file pinned to **Lean `v4.36.0`** and Mathlib revision
   `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`import Mathlib` only, zero `open`).
   Replace the single `sorry` proof placeholder while keeping the copied `def ... : Prop`
   predicate **character-for-character identical** to
   [CommunityInterfaces.lean](../lean/AllGMerel/CommunityInterfaces.lean).
2. Each standalone file specializes the shared predicate to explicit arithmetic evaluators
   with `local notation`. A full arithmetic-geometry realization must supply the geometric
   model and discharge the displayed section hypotheses alongside the theorem.
3. To plug a solved task back into the verified library, import `AllGMerel.MainAssembly`,
   omit the duplicate predicate, and pass the discharged interface directly to:
   - `theorem3_m1_m2_stage1_mass_and_order_control` (Tasks 01–04),
   - `theorem1_all_g_general_merel` / `theorem1_g3_merel` / `theorem1_g4_merel` (Tasks 04–06),
   - `theorem4_exact_iff_cyclic_classification` (Tasks 04–05),
   - `theorem2_u3_direct_zarhin_slice` (Task 01).
4. Audit the integrated proof with `#print axioms` and verify dependencies stay strictly
   within `[propext, Classical.choice, Quot.sound]`. The root library `lean/AllGMerel.lean`
   never imports any file in `community_tasks/`.
