import SerreUniformitySiegelAndNonSplitCartan.SusGOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem pslCardLt (hp : 5 ≤ p) (h : p < q) :
    Nat.card PSL(2, ZMod p) < Nat.card PSL(2, ZMod q) := by
  apply lt_of_mul_lt_mul_right _ (by decide : (0 : ℕ) ≤ 2)
  rw [pslCardTwice p (by omega), pslCardTwice q (by omega)]
  have h₂ : p^2 ≤ q^2 := Nat.pow_le_pow_left h.le _
  have h₁ : 0 < p^2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h h₁)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h₂ _))

theorem pslNonisomorphic (hp : 5 ≤ p) (hq : 5 ≤ q) (h : p ≠ q) :
    IsEmpty (PSL(2, ZMod p) ≃* PSL(2, ZMod q)) := by
  constructor
  intro e
  have eq := Nat.card_congr e.toEquiv
  rcases lt_or_gt_of_ne h with h | h
  · exact (pslCardLt hp h).ne eq
  · exact (pslCardLt hq h).ne eq.symm

theorem quasiSimple (hp : 5 ≤ p) :
    IsSimpleGroup PSL(2, ZMod p) ∧ commutator SL(2, ZMod p) = ⊤ := by
  have hc : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card, ZMod.card]; omega
  refine ⟨ProjectiveSpecialLinearGroup.rank_two_simple hc, ?_⟩
  apply SL2.commutator_eq_top (a := (2 : ZMod p))
  · have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  · intro he
    have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (show 3 < p by omega)
    apply nd
    rw [← ZMod.natCast_eq_zero_iff]
    linear_combination he

end SerreUniformitySiegelAndNonSplitCartan.Adelic
