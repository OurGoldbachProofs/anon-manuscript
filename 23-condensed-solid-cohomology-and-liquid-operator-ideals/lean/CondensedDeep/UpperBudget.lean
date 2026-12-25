import CondensedDeep.UpperSuffix

/-! Summing the profile error over all rows bought at once. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {U T X : ℝ}

lemma rescaled_slice (hl : 0 < L) (ha : 0 ≤ a) (hq : 0 ≤ Q) (ht : T = Real.sqrt a+Q)
    (r : ℝ) (hr : 0 < r) :
    4*r*L^3*a ≤ 3*L^4*(potential T-potential Q)*(root a)^2 + r^4*(27/16*(T^2-Q^2)) := by
  have hs := slice (div_pos hl hr).le ha hq ht
  field_simp at hs
  linarith only [hs]

lemma local_price (hp : 0 < P) (hu : 0 < U) (hl : 0 < L)
    (ha : 0 ≤ a) (hq : 0 ≤ Q) (he : T = Real.sqrt a+Q)
    (ht : T ≤ P) (hub : L^3*U ≤ 27/16*P^2)
    (hlo : 6/5*U ≤ Real.sqrt a*P) :
    4*L^3*a*P + 27/16/50*(U*(2*T-Real.sqrt a-P/80)-P^2*Real.sqrt a) ≤
      (3*L^4*(potential T-potential Q)*(root a)^2 + 27/16*(T^2-Q^2))*P := by
  let x := Real.sqrt a
  have hx : 0 < x := pos_of_mul_pos_left
    (lt_of_lt_of_le (show 0 < 6/5*U by positivity) hlo) hp.le
  let e := U/(200*x*P)
  have he' : e*(200*x*P) = U := div_mul_cancel₀ _ (by positivity)
  have ee : e ≤ 1/240 := by
    unfold e
    rw [div_le_iff₀ (by positivity)]
    change 6/5*U ≤ x*P at hlo
    linarith only [hlo]
  have eh : 0 < e := by unfold e; positivity
  have hh := rescaled_slice hl ha hq he (1-e) (by linarith only [ee])
  have hf : 4*e*(1-1/160) ≤ 1-(1-e)^4 := by
    linarith only [mul_nonneg (sq_nonneg e) (show 0 ≤ e*(4-e) by
      exact mul_nonneg eh.le (by linarith only [ee])),
      mul_le_mul_of_nonneg_left ee eh.le]
  have htq : 0 ≤ T^2-Q^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ hq (by rw [he]; exact le_add_of_nonneg_left hx.le) _)
  have hdx : 4*e*(1-1/160)*(T^2-Q^2)*P =
      U/50*(1-1/160)*(2*T-x) := by
    have heq : T^2-Q^2 = x*(2*T-x) := by change T=x+Q at he; rw [he]; ring
    rw [heq,← he']
    ring
  have hδ : U/50*(2*T-x-P/80) ≤ (1-(1-e)^4)*(T^2-Q^2)*P := by
    linarith only [hdx,mul_le_mul_of_nonneg_right hf (mul_nonneg htq hp.le),
      mul_le_mul_of_nonneg_right ht hu.le,mul_pos hu hx]
  have hα : 4*e*L^3*a*P ≤ 27/16/50*P^2*x := by
    have hs : x^2 = a := Real.sq_sqrt ha
    have ht' := mul_le_mul_of_nonneg_right hub hx.le
    rw [← he'] at ht'
    rw [← hs]
    linarith only [ht']
  change _ + 27/16/50*(U*(2*T-x-P/80)-P^2*x) ≤ _
  linarith only [hδ,hα,mul_le_mul_of_nonneg_right hh hp.le]

variable {I J : Type} [DecidableEq I] [DecidableEq J] {u : I → ℝ} {v : J → ℝ}
  {s : Finset I} {t : Finset J}

lemma balanced_small (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hU : 0 < mass u s) (hV : 0 < mass v t)
    (ha : Bad u s (rateAt (total v t) (mass v t)) 0)
    (hb : Bad v t (rateAt (total u s) (mass u s)) 0) :
    mass u s ≤ 74/10000*(total u s)^2 := by
  have hP := total_pos hu hU
  have hQ := total_pos hv hV
  have hu' := bad_defect hu hU (rate_positive hQ hV) ha
  have hv' := bad_defect hv hV (rate_positive hP hU) hb
  rw [rate_cube hQ.le hV] at hu'
  rw [rate_cube hP.le hU] at hv'
  have f (P Q U V : ℝ) (hp : 0 < P) (hv : 0 < V)
      (hh : 27/16*discount^3*Q^2/V*U*P^2+3/8*U^2 ≤ 27/16*P^4)
      (hk : P^2*V ≤ Q^2*U) : U ≤ 74/10000*P^2 := by
    have hs : 27/16*discount^3*P^4 ≤ 27/16*discount^3*Q^2/V*U*P^2 := by
      rw [show 27/16*discount^3*Q^2/V*U*P^2 = 27/16*discount^3*Q^2*U*P^2/V by ring,
        le_div_iff₀ hv]
      linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ 27/16*discount^3*P^2 by
        unfold discount; positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    unfold discount at hs hh
    linarith only [hs,hh,show 0 < P^4 by positivity]
  rcases le_total ((total u s)^2*mass v t) ((total v t)^2*mass u s) with h|h
  · exact f _ _ _ _ hP hV hu' h
  have hk := f _ _ _ _ hQ hU hv' h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hQ)
  linarith only [h,mul_le_mul_of_nonneg_left hk (sq_nonneg (total u s))]

end CondensedDeep
