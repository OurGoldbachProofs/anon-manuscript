import CondensedDeepExt.C3LayerBudget
import CondensedDeepExt.C3TailResult

/-! Pass from a uniform finite transfer certificate to the identity exponent. -/

noncomputable section
namespace CondensedDeepExt.C3Fixed

open CondensedDeep
open CondensedAnalytic.OperatorIdeals
open scoped Classical

theorem from_budget {Q r w : ℕ} {a : ℝ} (hr : 1 ≤ r) (ha : Tensor.expn < 2-a)
    (h : Budget Q r w a) :
    Tensor.expn ≤ (((r^2+w+w+1:ℕ):ℝ)/((r^2+w:ℕ):ℝ)) := by
  obtain ⟨K,hK⟩ := uniform ha h
  exact C3Tail.fixed_exp (r := r) (w := w) (K := K) hr Q
    (fun hq _ _ hQ => hK hq hQ)

end CondensedDeepExt.C3Fixed
