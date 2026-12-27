import SerreUniformitySiegelAndNonSplitCartan.SusGOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem earlierCardCoprime (hq : 5 ≤ q) (hpq : q < p) :
    p.Coprime (Nat.card SL(2, ZMod q)) := by
  have h₁ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have h₂ := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have gap : q + 1 < p := by rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩; omega
  have fac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, sq]
    omega
  rw [slCard q, fac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  have aux : ∀ n : ℕ, 0 < n → n < p → p.Coprime n :=
    fun _ hn hl => (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hl)
  exact ⟨aux q (by omega) hpq, aux _ (by omega) (by omega), aux _ (by omega) gap⟩

end SerreUniformitySiegelAndNonSplitCartan.Adelic
