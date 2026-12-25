import CondensedAnalytic.OperatorIdeals.C1Stability

/-! A uniform improvement to the two-sided peeling step,
provided a batch of heavy rows uses the stated discount. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
set_option maxRecDepth 8192
open Finset CondensedAnalytic.LiquidTheory.Price
variable {P Q U V x : ℝ}

def surcharge (P U V : ℝ) :=
  groupCost P U * root V / root ((1-loss)*U)

lemma rebate_pos : 0 < 1-loss := by norm_num [loss]
lemma fee_pos : 0 < extra := by norm_num [extra]

lemma surcharge_nn (hu : 0 < U) (hv : 0 < V) (P : ℝ) : 0 ≤ surcharge P U V :=
  div_nonneg (mul_nonneg (div_nonneg (mul_nonneg fee_pos.le (sq_nonneg _)) (root_nn hu.le))
    (root_nn hv.le)) (root_nn (mul_pos rebate_pos hu).le)

lemma charge (hp : 0 < P) (hu : 0 < U) (hv : 0 < V) (hq : 0 < Q)
    (hx : 0 ≤ x) (hmax : unitBound Q V x) (hc : P^2*V ≤ 2*(Q^2*U)) :
    3 * surcharge P U V * (root x)^2 ≤ 30 * extra * V := by
  have h₁ : x * P^2 ≤ 18 * V * U := by
    apply le_of_mul_le_mul_right _ (show 0 < Q^2*V by positivity)
    unfold unitBound at hmax
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ x*Q^2 by positivity),
      mul_le_mul_of_nonneg_right hmax (show 0 ≤ 2*U*Q^2 by positivity)]
  apply (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg (by norm_num)
    (surcharge_nn hu hv P)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) fee_pos.le) hv.le) (by decide : 3 ≠ 0)).mp
  have hb : surcharge P U V ^ 3 = extra^3 * (P^2)^2 / U * V / ((1-loss)*U) := by
    rw [surcharge,groupCost,div_pow,mul_pow,div_pow,mul_pow,
      root_cube hu.le,root_cube hv.le,root_cube (mul_pos rebate_pos hu).le,
      ← pow_mul,mul_comm 2 3,pow_mul,potential_cube hp.le]
  rw [mul_pow (3*_),(mul_pow (3:ℝ)),hb,← pow_mul (root x),mul_comm 2 3,pow_mul,root_cube hx]
  have he := fee_pos
  have hd := rebate_pos
  field_simp
  have h₂ := pow_le_pow_left₀ (mul_nonneg hx (sq_nonneg P)) h₁ 2
  unfold loss
  linarith only [h₂,show 0 ≤ V^2 * U^2 by positivity]

lemma saved (hp : 0 < P) (hu : 0 < U)
    (hr : floorRate * Q^2 ≤ rate P U ^ 3 * V) :
    27/16 * Q^2 ≤ rate P ((1-loss)*U)^3 * V * (1 - 30*extra) := by
  have he : rate P ((1-loss)*U)^3 * (1-loss) = rate P U ^ 3 := by
    rw [rate_pow hp.le (mul_pos rebate_pos hu),rate_pow hp.le hu]
    have h := rebate_pos
    field_simp
  have hn : 0 ≤ 1-30*extra := by norm_num [extra]
  apply le_of_mul_le_mul_right _ rebate_pos
  have hb : (27:ℝ)/16*(1-loss) ≤ floorRate*(1-30*extra) := by norm_num [floorRate,loss,extra]
  rw [← he] at hr
  linarith only [mul_le_mul_of_nonneg_right hr hn,mul_le_mul_of_nonneg_right hb (sq_nonneg Q)]

lemma nonempty_of_mass {I : Type} {f : I → ℝ} {s : Finset I}
    (h : 0 < mass f s) : s.Nonempty := by
  by_contra! he
  simp [he,mass] at h

theorem selection : Selection := by
  intro I J _ _ u v s l hu hv hU hV
  by_cases ha : uniformCut u v s l
  · exact Or.inl ha
  by_cases hb : uniformCut v u l s
  · exact Or.inr (Or.inl hb)
  have hP := total_pos hu hU
  have hQ := total_pos hv hV
  have hu' := failure_bad ha hV
  have hv' := failure_bad hb hU
  have h₁ := rate_gt hP hU
  have h₂ := rate_gt hQ hV
  have h₃ := nonempty_of_mass hU
  have h₄ := nonempty_of_mass hV
  obtain ⟨ha',hc⟩ := rate_compare hP hU hQ hV (ratio_bound hv h₄ h₁ hv')
  have hb' := (rate_compare hQ hV hP hU (ratio_bound hu h₃ h₂ hu')).1
  obtain ⟨hd,he⟩ := rigid hu hU h₂ hu' ha'
  have hf := (rigid hv hV h₁ hv' hb').2
  refine Or.inr (Or.inr ⟨hd,he,?_⟩)
  by_contra! hn
  let R := rate (total u s) ((1-loss)*mass u s)
  let b := surcharge (total u s) (mass u s) (mass v l)
  have hn' : 0 < (1-loss)*mass u s := mul_pos rebate_pos hU
  have hr : 0 < R := rate_gt hP hn'
  have hbad : Bad v l R b := by
    intro t ht ht'
    unfold R rate b surcharge
    rw [div_mul_eq_mul_div,div_lt_iff₀ (root_pos hn'),add_mul,div_mul_cancel₀ _ (root_pos hn').ne',
      mul_comm (pay _ _),add_comm]
    exact hn t ht ht'
  obtain ⟨i,hi,hm⟩ := exists_max_image l (fun j => root (v j)) h₄
  have hg := bad_bound hv hr l h₄ (positive_of_bad hv h₁ hv')
    (surcharge_nn hU hV (total u s)) hm hbad
  have hj := charge hP hU hV hQ (hv i) (hf i hi) hc
  have hk := saved hP hU hb'
  unfold R at hg
  linarith only [hg,hk,mul_le_mul_of_nonneg_right hj (pow_nonneg (rate_gt hP hn').le 3)]

end CondensedAnalytic.OperatorIdeals.C1
