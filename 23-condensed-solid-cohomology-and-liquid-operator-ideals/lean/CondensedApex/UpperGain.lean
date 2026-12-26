import CondensedApex.UpperTerms

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {m R l c H r : ℝ}

lemma SlopeOK.estimate {g X U : ℝ} (h : SlopeOK g l R)
    (hu : 0 < U) (hX : 0 ≤ X) (hX' : X ≤ U) (hg : g ≤ 1)
    (hr : 0 < R) (hr' : R ≤ X/U) :
    root (U-g*X) ≤ root U * (1-l*(X/U)) := by
  let z := X/U
  have hz : 0 ≤ z := div_nonneg hX hu.le
  have hz' : z ≤ 1 := (div_le_one hu).mpr hX'
  have hl := h.1
  have h₁ : l*z ≤ 1 := (mul_le_of_le_one_left hz h.2.1).trans hz'
  have h₂ : l*R ≤ 1 := (mul_le_mul_of_nonneg_left hr' hl.le).trans h₁
  have hc : 0 ≤ g-3*l+3*l^2*R-l^3*R^2 := by
    apply nonneg_of_mul_nonneg_right _ hr
    linarith only [h.2.2]
  have hc' : 1-g*z ≤ (1-l*z)^3 := by
    have hf : 0 ≤ g-3*l+3*l^2*z-l^3*z^2 := by
      change R ≤ z at hr'
      linarith only [hc,mul_nonneg (mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hr'))
        (show 0 ≤ 3-l*z-l*R by linarith only [h₁,h₂])]
    linarith only [mul_nonneg hz hf]
  have hn : 0 ≤ U-g*X := sub_nonneg.mpr ((mul_le_of_le_one_left hX hg).trans hX')
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (mul_nonneg (root_nn hu.le) (sub_nonneg.mpr h₁))
  rw [root_cube hn,mul_pow,root_cube hu.le]
  change U-g*X ≤ U*(1-l*z)^3
  have he : U*z = X := mul_div_cancel₀ _ hu.ne'
  linarith only [mul_le_mul_of_nonneg_left hc' hu.le,congrArg (fun x => g*x) he]

lemma fees (B : Terms m R l c H r) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (hp : p ⊆ s) (hR : R ≤ mass u p / mass u s)
    {w : ℝ} (hw : w ≤ 3/4) (N : ℝ) :
    let X := mass u p / mass u s
    let U := mass u s
    let z := large v t N w
    let e := large v t N (3/4)
    (∑ j ∈ z, root (v j)*root (U-gain (activityFlag v t N j)*mass u p)) ≤
      root U * pay v z * (1-l*X) + root U * pay v e * ((l-c)*X) := by
  dsimp only
  have hle : mass u p ≤ mass u s := sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hu i)
  have hh : large v t N (3/4) = (large v t N w).filter (fun j => 3/4 < rad v t N j) := by
    ext j
    simp only [large,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hw.trans_lt h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [hh,pay,pay,sum_filter,mul_sum,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [activityFlag,CondensedFrontier.Price.gain,decide_eq_true_eq]
  split_ifs
  · linarith only [mul_le_mul_of_nonneg_left
      (B.high.estimate hs (mass_nn hu p) hle (by norm_num) B.Rpos hR) (root_nn (hv j))]
  linarith only [mul_le_mul_of_nonneg_left
    (B.low.estimate hs (mass_nn hu p) hle (by norm_num) B.Rpos hR) (root_nn (hv j))]

end CondensedApex.Scale
