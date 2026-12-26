import CondensedApex.ProjectionProfiles
import CondensedDeepExt.C3TailResult

/-! Finite decompositions of the identity on real one-norm spaces.
The last step uses the uniform tail correction and then lets the
Grassmannian dimension tend to infinity. -/

noncomputable section
namespace CondensedApex.Projection
open CondensedDeep CondensedAnalytic.OperatorIdeals
open Module

theorem fixed {r : ℕ} (hr : 1 ≤ r) :
    Tensor.expn ≤ ((r^2+width r+width r+1:ℕ):ℝ) / ((r^2+width r:ℕ):ℝ) := by
  refine CondensedDeepExt.C3Tail.fixed_exp (K := Descent.factor (r+1) * leadingFactor r)
    hr 0 ?_
  intro q _ hq _ _ _ A
  have hm := leading (by omega : 3 ≤ q)
    (by simp : finrank (ZMod q) (Fin (2*r) → ZMod q) = 2*r) A
  have hn : Fintype.card (Fin (r^2+width r) → ZMod q) = q^(r^2+width r) := by simp [ZMod.card]
  rw [hn,Nat.cast_pow] at hm
  refine hm.mono ?_
  rw [pow_add,pow_add,pow_one]
  have hu := leadingFactor_pos r
  have hv := Descent.factor_nn (r+1)
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  rw [← mul_assoc (Descent.factor (r+1) * leadingFactor r)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hp)
  exact le_of_eq (by ring)

theorem finite_exponent : Tensor.expn ≤ 133/83 := by
  apply le_of_forall_gt
  intro x hx
  have hx' := sub_pos.mpr hx
  obtain ⟨r,hr⟩ := exists_nat_gt (7/(x-133/83))
  have hp : (0:ℝ) < r := (show 0 < 7/(x-133/83) by positivity).trans hr
  have hr' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have h2 : ((50*r^2/33:ℕ):ℝ)*33 ≤ 50*(r:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (50*r^2) 33
  have hw : (width r:ℝ) ≤ 50*(r:ℝ)^2/33 + r + 5 := by
    unfold width
    push_cast
    linarith only [h2]
  have hz := mul_lt_mul_of_pos_right ((div_lt_iff₀ hx').mp hr) hp
  apply (fixed hr').trans_lt
  apply (div_lt_iff₀ (by positivity : 0 < ((r^2+width r:ℕ):ℝ))).mpr
  push_cast
  linarith only [hw,h1,hz,mul_nonneg hx'.le (Nat.cast_nonneg (α := ℝ) (width r))]

theorem identity_exponent :
    C3.exponent ≤ 133/83 ∧ (133:ℝ)/83 < 160241/100000 :=
  ⟨Tensor.lower.trans finite_exponent,by norm_num⟩

end CondensedApex.Projection
