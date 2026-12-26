import CondensedZenith.DirectMatrix
import CondensedDeepExt.C3TailResult

/-! The full set of rectangular maps already has the required cardinality.
No sparse tail estimate is used. -/

noncomputable section
open Module CondensedDeep CondensedDeep.Grass
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedDeepExt.C3Tail
open scoped Classical
namespace CondensedZenith.Direct

theorem finite_field {r q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) :
    HalfCost (eye (ι := Fin (6*r^2) → ZMod q))
      (multiplier r * (q:ℝ)^(6*r^2+allocation r)) := by
  let V := Fin (2*r) → ZMod q
  let Y := Fin (3*r) → ZMod q
  let G := Fin (6*r^2) → ZMod q
  have hn : finrank (ZMod q) V = 2*r := by simp [V]
  have hb : finrank (ZMod q) Y = 3*r := by simp [Y]
  let _ := hom_finite (q := q) V Y
  let _ := Fintype.ofFinite (V →ₗ[ZMod q] Y)
  have hc : Fintype.card G = q^(6*r^2) := by simp [G,ZMod.card]
  have he : Fintype.card G = Fintype.card (V →ₗ[ZMod q] Y) := by
    rw [hc,Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,hn,hb]
    ring_nf
  let e := Fintype.equivOfCardEq he
  have h := distinct hq hn hb e e.injective
  rw [hc,Nat.cast_pow,mul_assoc,← pow_add] at h
  exact h

theorem fixed {r : ℕ} (hr : 1 ≤ r) :
    Tensor.expn ≤ ((6*r^2+allocation r:ℕ):ℝ) / ((6*r^2:ℕ):ℝ) := by
  refine limit_bound (Q := 3) (K := multiplier r) (by positivity) ?_
  intro q _ hq
  have ha := Descent.factor_nn (2*r+1)
  have hb := CondensedApex.Projection.leadingFactor_pos (3*r)
  exact (finite_field hq).mono (le_mul_of_one_le_right (by unfold multiplier; positivity)
    (one_le_pow₀ (digits_ge q)))

theorem finite_exponent : Tensor.expn ≤ 11/7 := by
  apply le_of_forall_gt
  intro x hx
  have hx' := sub_pos.mpr hx
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(x-11/7))
  have hp : (0:ℝ) < r := (show 0 < 1/(x-11/7) by positivity).trans hr
  have hr' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have h₂ : ((24*r^2/7:ℕ):ℝ)*7 ≤ 24*(r:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (24*r^2) 7
  have hz := mul_lt_mul_of_pos_right ((div_lt_iff₀ hx').mp hr) hp
  apply (fixed hr').trans_lt
  apply (div_lt_iff₀ (by positivity : 0 < ((6*r^2:ℕ):ℝ))).mpr
  unfold allocation
  push_cast
  linarith only [h₁,h₂,hz]

theorem identity_exponent :
    C3.exponent ≤ 11/7 ∧ (11:ℝ)/7 < 158/100 ∧ (158:ℝ)/100 < 160/100 :=
  ⟨Tensor.lower.trans finite_exponent,by norm_num⟩

end CondensedZenith.Direct
