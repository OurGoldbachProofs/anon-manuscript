# Li–Liu operator community tasks

Each [www.goldbach.tech](https://www.goldbach.tech) task has a **480-point base**.
Section numbers follow [Corollaries on the Li–Liu Operator](../paper/main.pdf).
All six tasks are open. Each target is conditional on the hypotheses printed in its file.

| Task | Theorem to supply | Base | Paper | Reduction |
|---|---|---:|---|---|
| [01](Task01_ShiftedStripAnalyticInput.lean) | `proved_ShiftedStripAnalyticInput` | 480 | §2, Theorem 2.1 | Restore boundary weights to the GRH and sieve estimates. Combine Riesz normalization, Mellin testing and the Schur estimate. |
| [02](Task02_TwoConductorAnalyticInput.lean) | `proved_TwoConductorAnalyticInput` | 480 | §3, Theorem 3.1 | Apply odd orthogonality, identify restriction by adjunction and convert the Plancherel bound. |
| [03](Task03_BetaKernelAnalyticInput.lean) | `proved_BetaKernelAnalyticInput` | 480 | §4, Theorem 4.1 | Sum pole and regular singular-value majorants on both strips, transfer left-block area and use dense detection. |
| [04](Task04_CentralCompressionAnalyticInput.lean) | `proved_CentralCompressionAnalyticInput` | 480 | §5, Theorem 5.1 | Bound both Riesz maps and sum rank-two rectangle costs at each depth under the central mass estimate. |
| [05](Task05_ShortDivisorAnalyticInput.lean) | `proved_ShortDivisorAnalyticInput` | 480 | §6, Theorem 6.1 | Difference GRH progression endpoints and pass the two RH Möbius moments to convergent series. |
| [06](Task06_ZeroSumTruncationInput.lean) | `proved_ZeroSumTruncationInput` | 480 | §7, Theorem 7.1 | Combine three discarded ranges with the explicit formula and compare the maximizing Rayleigh vectors. |

## Integration

1. Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start from one standalone file. Keep its sole import, data definitions, predicate, variables and target fixed. Replace the proof placeholder.
2. Run `lake env lean community_tasks/Task01_ShiftedStripAnalyticInput.lean` with the chosen filename. A completed contribution should compile without warnings. Audit the target with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
3. In the library, import [CommunityInterfaces](../lean/LiLiuOperatorCorollaries/CommunityInterfaces.lean), omit the duplicate definitions and retain the section with its explicit hypotheses. Apply the result to the same model in [MainAssembly](../lean/LiLiuOperatorCorollaries/MainAssembly.lean). The library never imports these templates.
4. A proof of a task supplies a reduction. To instantiate the paper, also justify the section hypotheses for the actual operators, tests and prime sums. In 03 identify the sequences with the corresponding singular values. In 05 use a fixed exponent strictly between zero and one half and supply the interval partial summation, Euler convolution, correction and trace estimates of `PeelTransfer` and `PeelTraceConclusion`. In 06 choose either zero statistic, count the ordered prime pairs with the same atoms throughout and justify the truncation estimates for the stated derivative order. Positivity of the truncated statistic remains a separate question.
