# Community Tasks Manifest

Each open [www.goldbach.tech](https://www.goldbach.tech) task uses a **480-point base** and a standalone `import Mathlib`-only Lean 4.36.0 template (Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Open Tasks (0 Remaining)

All **10** standalone community task interfaces for this monograph have been proved in Lean 4.36.0 (`0 sorry`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, 6/6 independent kernels verified on `GridTask`) and integrated directly into `lean/`.

## Discharged and Integrated Interfaces (10 Completed)

The following ten interfaces have been completely proved in Lean 4.36.0 (`0 sorry`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, kernel-replayed via `leanchecker`) and integrated directly into `lean/`:

| # | Discharged declaration | Library module | Scope |
|---:|---|---|---|
| 1 | `proved_ShiftedStripAnalyticInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§18) shifted-strip boundary-weight and Schur reduction |
| 2 | `proved_TwoConductorAnalyticInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§19) odd-character orthogonality, adjoint restriction, and Plancherel weight transfer |
| 3 | `proved_BetaKernelAnalyticInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§20) singular-value majorant summation, left-block area transfer, and dense detection |
| 4 | `proved_CentralCompressionAnalyticInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§21) Riesz norm comparison and dyadic rank-two rectangle summation |
| 5 | `proved_ShortDivisorAnalyticInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§22) GRH progression endpoint differencing and convergent Möbius tail limit |
| 6 | `proved_ZeroSumTruncationInput` | [AnalyticInputReductions.lean](../lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean) | Part V (§23) three-range truncation combination and extremal Rayleigh Lipschitz comparison |
| 7 | `CentralZeroDensity.Inputs.sampling_sixteen` & `sampling_exists` | [Sampling.lean](../lean/CentralZeroDensity/Sampling.lean) | Dual Fourier large sieve (`Sampling 16`) on arbitrary translated frequency blocks |
| 8 | `CentralZeroDensity.Inputs.proved_GridTask` (`GridTask` from `PrimitiveGRH`) | [GridTask.lean](../lean/CentralZeroDensity/GridTask.lean) | Stronger `grid_six` (`C * log(3X)^6` vs `log^8(3X)`) deduced from `PrimitiveGRH` alone with zero extra hypotheses (6/6 independent kernels accepted; adapted lemmas carry Apache 2.0 attribution in `lean/CentralZeroDensity/LICENSE-GridTask`) |
| 9 | `UniversalTwoTorsion.Frequency.uniformFourier_proved` | [FourierProof.lean](../lean/UniversalTwoTorsion/FourierProof.lean) | Characteristic-2 block orthogonality expansion (`UniformFourier`) for arbitrary `k` |
| 10 | `UniversalTwoTorsion.Frequency.uniformPointCount_proved` | [PointCountProof.lean](../lean/UniversalTwoTorsion/PointCountProof.lean) | Uniform finite-field frequency count (`UniformPointCount`, $C(s) = 2^s(2s+4)^s$), closing `universalBinary_unconditional` and `universalBinary_closed` with zero unproved inputs |

## Integration Protocol for Open Tasks

1. Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start from the standalone template, keep its sole `import Mathlib`, definitions, and target signature verbatim, and replace `sorry`.
2. Verify zero errors and zero warnings with `lake env lean community_tasks/Task01_CentralZeroDensityGridTask.lean` and confirm `#print axioms CentralZeroDensity.Inputs.proved_GridTask` uses only a subset of `[propext, Classical.choice, Quot.sound]`.
3. When integrating into `lean/CentralZeroDensity/`, import `CentralZeroDensity.Inputs` and omit duplicate definitions. The library never imports files from `community_tasks/`.
4. Remaining paper-level analytic instantiations beyond the standalone Lean interfaces above (instantiating the concrete Li–Liu operators in Part V, §§18–23, and supplying the circle-method `ShortArc`, `Fourth`, and `Transfer` estimates for `CentralZeroDensity` in Part IV from the paper's analytic proofs) are documented in the manuscript.
