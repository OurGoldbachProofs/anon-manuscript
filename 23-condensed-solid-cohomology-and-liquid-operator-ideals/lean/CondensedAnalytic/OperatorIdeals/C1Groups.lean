import CondensedAnalytic.OperatorIdeals.C1Batch

/-! A finite set of rows either has little mass or contains a profitable
group. The alternative iterates without choosing a partition in advance. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price Finset
variable {I : Type} {u : I → ℝ} {s : Finset I} {P U x : ℝ}

def allowance (P U X p : ℝ) :=
  (1-contraction)*X + contraction*(U*p/(2*P)+U/100)

lemma allowance_add (P U X Y p q : ℝ) (hp : 0 < P) (hu : 0 < U) (ht : 0 ≤ p) :
    (1-contraction)*X + allowance P U Y q ≤ allowance P U (X+Y) (p+q) := by
  unfold allowance
  have h : 0 ≤ contraction * (U*p/(2*P)) := by unfold contraction; positivity
  rw [mul_add U p q,add_div]
  linarith only [h]

lemma group_boundary (P U : ℝ) (hp : 0 < P) (hu : 0 < U) :
    allowance P U U P ≤ (1-loss)*U := by
  unfold allowance contraction loss
  rw [show U*P/(2*P) = U/2 by field_simp]
  linarith

lemma group_charge (hp : 0 < P) (hu : 0 < U) (hx : 0 ≤ x)
    (hm : (batch:ℝ)*U^2 ≤ 4*x*P^2) :
    root x ≤ groupCost P U / U * x := by
  have hg : 0 ≤ groupCost P U := by unfold groupCost extra; exact div_nonneg (by positivity) (root_nn hu.le)
  apply (pow_le_pow_iff_left₀ (root_nn hx) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [root_cube hx,mul_pow,div_pow,groupCost,div_pow,mul_pow,
    show ((potential P)^2)^3 = (P^2)^2 by rw [← pow_mul,mul_comm,pow_mul,potential_cube hp.le],
    root_cube hu.le]
  field_simp
  have hh := pow_le_pow_left₀ (by positivity) hm 2
  unfold batch at hh
  unfold extra
  push_cast at hh
  linarith only [mul_le_mul_of_nonneg_right hh hx,show 0 ≤ P^4*x^3 by positivity]

lemma group_select (hp : 0 < P) (hu : 0 < U) (hl : light P U)
    (h : ∀ i, 0 ≤ u i) (hm : ∀ i ∈ s, unitBound P U (u i)) :
    mass u s ≤ allowance P U (mass u s) (total u s) ∨
    ∃ p ⊆ s, p.card = batch ∧ root (mass u p) ≤ groupCost P U / U * mass u p := by
  classical
  let H := s.filter (fun i => U ≤ 2*P*Real.sqrt (u i))
  have Hs : H ⊆ s := filter_subset ..
  by_cases hc : batch ≤ H.card
  · obtain ⟨p,hs,he⟩ := exists_subset_card_eq hc
    refine Or.inr ⟨p,hs.trans Hs,he,group_charge hp hu (mass_nn h _) ?_⟩
    have hw (i) (hi : i ∈ p) : U^2 ≤ u i * (4*P^2) := by
      have hh := pow_le_pow_left₀ hu.le (mem_filter.mp (hs hi)).2 2
      rw [mul_pow,Real.sq_sqrt (h _)] at hh
      linarith
    have hg := sum_le_sum hw
    rw [sum_const,nsmul_eq_mul,he,← sum_mul] at hg
    unfold mass
    linarith
  have hc' : (H.card:ℝ) ≤ (batch:ℝ) := Nat.cast_le.mpr (le_of_not_ge hc)
  have ht : mass u H ≤ U/100 := by
    have hw : mass u H * P^2 ≤ H.card * (9*U^2) := by
      rw [mass,sum_mul,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => hm i (Hs hi)
    have hf : U * (10:ℝ)^33 ≤ P^2 := (le_div_iff₀ (by norm_num)).mp hl
    have hb := hw.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
    unfold batch at hb
    push_cast at hb
    apply le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_left hf hu.le,sq_nonneg U]
  have hr : mass u (s \ H) ≤ U * total u s / (2*P) := by
    rw [le_div_iff₀ (by positivity),mass,sum_mul,total,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show s \ H ⊆ s from sdiff_subset)
      (fun i _ _ => mul_nonneg hu.le (Real.sqrt_nonneg (u i))))
    apply sum_le_sum
    intro i hi
    have hw : 2*P*Real.sqrt (u i) ≤ U := le_of_not_ge fun hi' =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hi'⟩)
    have he := mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (u i))
    rw [mul_assoc (2*P),← sq,Real.sq_sqrt (h i)] at he
    linarith
  have heq : mass u (s \ H) + mass u H = mass u s := sum_sdiff Hs
  left
  unfold allowance contraction
  linarith only [heq,hr,ht]

end CondensedAnalytic.OperatorIdeals.C1
