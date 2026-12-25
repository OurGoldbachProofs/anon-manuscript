import CondensedDeepExt.PriceBalance

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

/-- Fraction of the total width guaranteed before deducting the initial budget. -/
def curve (w : ℝ) := 159/160 * (2*w-2*w^2+w^3)

lemma curve_step {h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) (hw' : w+h ≤ 141/1000) :
    (1+h)*curve (w+h) ≤ (1-h)*curve w + h*(2-1/80) := by
  unfold curve
  linarith only [
    mul_nonneg (show 0 ≤ h^3 by positivity) (show 0 ≤ 1-h-3*w by linarith),
    mul_nonneg (show 0 ≤ h^2*w by positivity) (show 0 ≤ 1-3*w by linarith),
    mul_nonneg (show 0 ≤ h*w^2 by positivity) (show 0 ≤ 1-2*w by linarith)]

lemma advance {h w a x z z' d : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hw' : w+h ≤ 141/1000) (hz : z' ≤ z) (hz' : z ≤ d)
    (hc : curve w + z ≤ a+d)
    (hnext : h*(2*(1-a)-x-1/80) ≤ x+z-z') :
    curve (w+h) + z' ≤ a+x+d := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+h by positivity)
  linarith only [curve_step hh hw hw',hnext,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-h by linarith),
    mul_le_mul_of_nonneg_left hz hh,mul_le_mul_of_nonneg_left hz' hh]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s r : Finset I}
  {b M : ℝ}

def slack (u : I → ℝ) (r : Finset I) (L P b M : ℝ) :=
  50 * (27/16*(total u r)^2 + 3*L^3*b*M^2 - L^3*mass u r) / (27/16*P^2)

lemma stock_step (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hu' : 0 < U)
    (hl : 0 < L) (ht : total u r ≤ P) (hb : 0 ≤ b)
    (hm : ∀ j ∈ r, root (u j) ≤ M) (hc : L^3*U ≤ 27/16*P^2)
    {i : I} (hi : i ∈ r) (hx : 6/5*U ≤ Real.sqrt (u i)*P) :
    let m := root (u i)
    let x := Real.sqrt (u i)/P
    let r' := r.erase i
    let b' := b + m - L*(credit u r-credit u r')
    let z := slack u r L P b M
    let z' := slack u r' L P b' m
    z' ≤ z ∧ U/P^2*(2*(total u r/P)-x-1/80) ≤ x+z-z' := by
  dsimp only
  have he : total u r = Real.sqrt (u i)+total u (r.erase i) := (add_sum_erase r _ hi).symm
  have ha : mass u r = u i+mass u (r.erase i) := (add_sum_erase r _ hi).symm
  have hn := total_nn u (r.erase i)
  have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nn (hu i)) (hm i hi) 2)
    (show 0 ≤ 3*L^3*b by positivity)
  have hc' := congrArg (fun t => L^3*t) (root_cube (hu i))
  unfold slack credit
  rw [ha]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hm',hc',slice hl.le (hu i) hn he]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right hm' hp.le,
      congrArg (fun t => t*P) hc',local_price hp hu' hl (hu i) hn he ht hc hx]

/-- A suffix of width at least 73 percent still has an eligible row. -/
lemma next_row (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hu' : 0 < U) (hl : 0 < L)
    (hs : total u s = P) (hm : mass u s = U) (hb : Bad u s L 0)
    (hlo : 1-39/1000000 ≤ ratio P U L)
    (hh : L^3*U ≤ 27/16*P^2) (ht : U ≤ 94/10000*P^2)
    (hr : r ⊆ s) (hw : 73/100*P ≤ total u r) :
    ∃ i ∈ r, 6/5*U ≤ Real.sqrt (u i)*P := by
  have hv : total u r ≤ P := hs ▸
    (show total u r ≤ total u s from sum_le_sum_of_subset_of_nonneg hr
      fun _ _ _ => Real.sqrt_nonneg _)
  have hlow : (1-39/1000000)*(27/16*P^2) ≤ L^3*U :=
    (mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ 27/16*P^2)).trans_eq (ratio_identity hp)
  have hwidth (i) (hi : i ∈ s) : Real.sqrt (u i) ≤ 150/10000*(13/10*P) := by
    have hcut := hb {i} (singleton_subset_iff.mpr hi) (by simp)
    rw [zero_add,pay,sum_singleton,sdiff_singleton_eq_erase,credit,hs,credit] at hcut
    have he : P = Real.sqrt (u i) + total u (s.erase i) := hs.symm.trans (add_sum_erase s _ hi).symm
    have hs' : 2*L*Real.sqrt (u i) ≤ 3*root P*root (u i) := by
      linarith only [mul_le_mul_of_nonneg_left (concave_step hp.le (total_nn u (s.erase i))) hl.le,
        mul_lt_mul_of_pos_left hcut (root_pos hp),congrArg (fun t => L*t) he]
    have he' := pow_le_pow_left₀ (show 0 ≤ 2*L*Real.sqrt (u i) by positivity) hs' 3
    rw [mul_pow,mul_pow,mul_pow,mul_pow,root_cube hp.le,root_cube (hu i),
      pow_succ (Real.sqrt (u i)) 2,Real.sq_sqrt (hu i)] at he'
    have hs'' : 8*L^3*Real.sqrt (u i) ≤ 27*P :=
      le_of_mul_le_mul_right (by linarith only [he']) (positive_of_bad hu hl hb i hi)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [mul_le_mul_of_nonneg_right hs'' hu'.le,mul_le_mul_of_nonneg_right ht hp.le,
      mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg (u i)),show 0 < P^3 by positivity]
  by_contra! hn
  have hsmall (i) (hi : i ∈ r) : L^3*Real.sqrt (u i) ≤ 27/16*(2*total u r-20/100*(13/10*P)) := by
    apply le_of_mul_le_mul_right _ hu'
    linarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (u i)),
      mul_le_mul_of_nonneg_right hw hu'.le,mul_lt_mul_of_pos_right (hn i hi) hp]
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
  have hd := suffix_dual hu (show 0 < 13/10*P by positivity) hl
    (by linarith only [hv,hp] : total u r ≤ _) (by linarith only [hw,hp])
    hwidth le_rfl hsmall (.inl hr) (le_refl (0:ℝ)) (fun i hi => hM ⟨i,hi,rfl⟩) hb
  rw [hs,hm,premium,min_eq_right hv,max_eq_left (by linarith only [hp])] at hd
  linarith only [hd,hlow,sq_pos_of_pos hp]

end CondensedDeepExt.Price
