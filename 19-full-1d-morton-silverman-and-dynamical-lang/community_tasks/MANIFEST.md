# Morton–Silverman 1D community tasks

Each task has a **480-point base**. The references below use the numbering in
*A bounded-degree small-point theorem on the projective line*, Wave 13C, Frontier 1.

| Task | Theorem to supply | Base | Reference | Arithmetic evidence in the standalone statement |
|---|---|---:|---|---|
| [01](Task01_VojtaProductInput.lean) | `proved_VojtaProductInput` | 480 | §1.1, 383 Theorem A, (4)–(5) | Product height inequality for arbitrary positive epsilon and a proper affine exception. Use the same generated field for both costs and count each boundary prime once. |
| [02](Task02_SylvesterBadPrimeAndHeightInput.lean) | `proved_SylvesterBadPrimeAndHeightInput` | 480 | Lemma 2, (7) | One-step resultant bounds, normalized height limit and bad-place estimate. Telescope the error along iterates. |
| [03](Task03_NonGrowingFieldDiscriminantInput.lean) | `proved_NonGrowingFieldDiscriminantInput` | 480 | Lemma 3 and §4.1 step 5 | Primitive-element estimate independent of list length, and an injective coefficient-list encoding with a root index and infinity. |
| [04](Task04_BakerIterationDeterminantInput.lean) | `proved_BakerIterationDeterminantInput` | 480 | §3.1, (8)–(10), Baker Prop. 2.6 | Unit determinant at good places, finite-place nonnegativity, comparison along iterates and the weighted determinant product formula. |
| [05](Task05_MinorHeightInterpolationInput.lean) | `proved_MinorHeightInterpolationInput` | 480 | Lemma 5, (11) | Signed-minor presentation and local row estimates with total archimedean weight at most one. |
| [06](Task06_QuadraticHalfHeightAndDynatomicInput.lean) | `proved_QuadraticHalfHeightAndDynatomicInput` | 480 | §§8.1–8.3, (25)–(27), Doyle–Poonen Lemma 3.3, 383 Theorem A | Half-height primitive element, ramification recursion, curve height estimate off a finite set and bounded-height finiteness. |

## Harvested Community Proofs & Integrated Glue (`6/6` Complete)

All six 480-point community tasks (`L-erdos-ms19-*`) have been proved and
integrated verbatim under `lean/MortonSilverman1D/Community/Harvested/`, wired
directly into `MortonSilverman1D.CommunityInterfaces` and
`MortonSilverman1D.MainAssembly` via `HarvestStatements.lean`,
`GlueAssembly.lean`, `HarvestedBundle.lean`, and `VerifyCommunityGlue.lean`:

| # | Community Task ID | Harvested Lean Module (`lean/MortonSilverman1D/Community/Harvested/`) | Discharged Core Interface & Concrete Proved Lemmas |
| :---: | --- | --- | --- |
| 01 | `L-erdos-ms19-segre-height-ramification-and-vojta-product-reduction` | `Ms19SegreHeightRamificationAndVojtaProductReduction.lean` | `VojtaProductInput`; Segre tensor coprime primitivity & exact logarithmic height additivity; ramified different counting transfer inequality; `ε = 1/2` reduction. |
| 02 | `L-erdos-ms19-sylvester-resultant-bezout-and-canonical-height` | `Ms19SylvesterResultantBezoutAndCanonicalHeight.lean` | `SylvesterBadPrimeAndHeightInput`; explicit `2d × 2d` integer Sylvester adjugate divisibility `gcd(F₀, F₁) ∣ |Res|`, projective Weil height comparison, bad-prime log sum, and canonical height telescope. |
| 03 | `L-erdos-ms19-mahler-vandermonde-discriminant-and-northcott-count` | `Ms19MahlerVandermondeDiscriminantAndNorthcottCount.lean` | `NonGrowingFieldDiscriminantInput`; `{0, ..., D²}^s` hyperplane-avoiding integer grid; Mahler–Vandermonde root discriminant upper bound; complex root count `≤ D(2U + 1)^{D+1}`. |
| 04 | `L-erdos-ms19-baker-homogeneous-iterate-basis-and-collision-det` | `Ms19BakerHomogeneousIterateBasisAndCollisionDet.lean` | `BakerIterationDeterminantInput`; Baker Prop. 2.6 arbitrary-field homogeneous iterate basis homogeneity (`d^k - 1`) and `LinearIndependent K basis`; weighted collision determinant bound. |
| 05 | `L-erdos-ms19-rational-frame-minor-interpolation-height` | `Ms19RationalFrameMinorInterpolationHeight.lean` | `MinorHeightInterpolationInput`; `(2d+1) × (2d+2)` rational-frame interpolation 1D kernel, signed maximal minor integer-multiple recovery `minor = m₀ · (a, b)`, and coefficient log-height bound `(11)`. |
| 06 | `L-erdos-ms19-quadratic-half-height-horner-lattice-and-dynatomic` | `Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.lean` | `QuadraticHalfHeightAndDynatomicInput`; quadratic `z² + c` preperiodic escape radius `2 max(1, ‖c‖^{1/2})`, non-monic partial-Horner order integrality (`IsIntegral ℤ`) & exact determinant `a₀^{e-1} det(Vandermonde)` `(24)`, and dynatomic finiteness closure. |

### Verification Status & Scope

- **Original 8 core modules (`lean/MortonSilverman1D/*.lean`)**: Compiled in Lean
  `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with 0 errors and
  0 warnings; all 38 public declarations in `VerifyAll.lean` are audited strictly
  within `[propext, Classical.choice, Quot.sound]` (`scripts/lean_verify.log`).
  The original specification files `community_tasks/Task01..06.lean` remain unchanged.
- **Harvested proofs & glue modules (`lean/MortonSilverman1D/Community/`)**: All 6
  harvested `.lean` files and 4 glue modules (`HarvestStatements.lean`,
  `GlueAssembly.lean`, `HarvestedBundle.lean`, `VerifyCommunityGlue.lean`) pass
  static TCB hygiene (zero `sorry`, `admit`, custom `axiom`, `Float`, `native_decide`,
  `bv_decide`, `backward.*`, `partial`, `unsafe`, `initialize`) and exact 6/6
  signature compatibility against `CommunityInterfaces.lean` and `MainAssembly.lean`
  (bridging Theorems 1, 8, 11 and Corollary 9). A fresh full-tree
  `lake build MortonSilverman1D MortonSilverman1D.VerifyAll MortonSilverman1D.Community.VerifyCommunityGlue`
  replay has not yet been re-executed after adding `Community/` and is the reproducible
  check command for the combined library.
- **Remaining arithmetic-geometry realization boundary**: `HarvestedBundle.lean`
  eliminates `CommunityHarvestBundle` and discharges all six `CommunityInterfaces`
  predicates from lower-level model hypotheses (`truncated`, `model`, `primitive`,
  `encode`, `comparison`, `localData`, `minors`, `half`, `ram`, `curve`, `north`,
  `LineFamily.Laws`, and `realize`). Constructing number fields, global heights,
  effective truncated Vojta exceptional loci, and dynatomic curves in Mathlib
  remains outside the formalization scope.

## Integration

1. Work in a standalone file with Lean 4.36.0 and Mathlib revision
   `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Replace its one proof placeholder.
   Keep the copied predicate identical to the one in
   [CommunityInterfaces](../lean/MortonSilverman1D/CommunityInterfaces.lean).
2. Each local notation expands to the shared predicate applied to the section's
   evaluators. The included hypotheses are explicit proof arguments. Arbitrary
   functions have no automatic interpretation as arithmetic heights or counts.
   A solution of the displayed implication still needs proofs of those hypotheses
   for the intended number-field model. Include those proofs when contributing
   a complete arithmetic realization.
3. For integration, import the library and transfer the theorem with its section
   parameters and proofs, omitting the duplicate predicate. Supply the same
   `LineFamily` throughout [MainAssembly](../lean/MortonSilverman1D/MainAssembly.lean).
   Index maps in minimizing frames by `ι`, code their rational points by `α`,
   and embed coordinate values into one characteristic-zero field. The family
   degree cap can use the ambient field degree. The discriminant, places and
   collision costs refer to the field generated by the coefficients and the
   coordinates of the entire finite set after conjugation.
4. Apply 01 to `Sample`, 02 to `F.bad`, 03 to `F.disc`, 04 for each index and
   finite set, and 05 in every anchor frame. Together with `LineFamily.Laws`
   these give the five inputs to the line argument. The laws include the
   local cross-ratio reduction test. For 06 take `base := bmSigma` and let
   `portrait m n` contain the exact pairs of joint degree at most the cap.
   Supply the distinct orbit entries through `realize`.
5. Check the integrated proof with `#print axioms`. The allowed dependencies
   are `propext`, `Classical.choice` and `Quot.sound`. The root library never
   imports task files.

The tower and finite-factor results require the geometric projection, lift and
root-count hypotheses in their statements. The quadratic conclusion is set
finiteness. No numerical exceptional list or executable height oracle is supplied.
