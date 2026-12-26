import OddPrimeSelmerLifting.Radical
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Radical
open Finset
variable {V : Type} [Fintype V] [Zero V] {ℓ : ℕ}

/-- Count only incidences away from zero. The strict inequality is
the exact finite-size threshold for this first moment. -/
theorem threshold (P : Finset ℕ) (rad : ℕ → V → Prop)
    [∀ p, DecidablePred (rad p)] [∀ v, DecidablePred (fun p => rad p v)]
    {b : ℕ}
    (edge : ∀ v : V, v ≠ 0 → #{p ∈ P | rad p v} ≤ b)
    (small : (Fintype.card V - 1) * b < P.card * (ℓ^2-1)) :
    ∃ p ∈ P, #{v : V | rad p v} < ℓ^2 := by
  classical
  let T := (univ : Finset V).erase 0
  have ht : #T = Fintype.card V - 1 := card_erase_of_mem (mem_univ _)
  have total : (∑ p ∈ P, #{v ∈ T | rad p v}) = ∑ v ∈ T, #{p ∈ P | rad p v} := by
    have cnt {U : Type} (S : Finset U) (f : U → Prop) [DecidablePred f] :
        #{x ∈ S | f x} = ∑ x ∈ S, if f x then 1 else 0 := by
      simp only [sum_boole,Nat.cast_id]
    simp only [cnt]
    rw [sum_comm]
  by_contra! fail
  have lo : P.card * (ℓ^2-1) ≤ ∑ p ∈ P, #{v ∈ T | rad p v} := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have e : univ.filter (rad p) ⊆ insert 0 (T.filter (rad p)) := by
      intro v hv
      by_cases z : v = 0
      · simp [z]
      · exact mem_insert_of_mem (mem_filter.mpr
          ⟨mem_erase.mpr ⟨z,mem_univ _⟩,(mem_filter.mp hv).2⟩)
    have := (fail p hp).trans ((card_le_card e).trans (card_insert_le _ _))
    exact Nat.sub_le_iff_le_add.mpr this
  rw [total] at lo
  have hi := sum_le_sum (s := T) (f := fun v => #{p ∈ P | rad p v})
    (g := fun _ => b) (fun v hv => edge v (mem_erase.mp hv).1)
  rw [sum_const, smul_eq_mul, ht] at hi
  exact (not_le.mpr small) (lo.trans hi)

/-- The integral multiplier can be raised from 2ℓ to ℓ²−1. -/
theorem small_kernel (P : Finset ℕ) (hp : P.Nonempty) (rad : ℕ → V → Prop)
    [∀ p, DecidablePred (rad p)] [∀ v, DecidablePred (fun p => rad p v)]
    (hℓ : 3 ≤ ℓ)
    (edge : ∀ v : V, v ≠ 0 →
       Fintype.card V * #{p ∈ P | rad p v} ≤ (ℓ^2-1) * P.card) :
    ∃ p ∈ P, #{v : V | rad p v} < ℓ^2 := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let b := (ℓ^2-1) * P.card / n
  apply threshold P rad (b := b)
  · exact fun v hv => (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact edge v hv)
  · rw [mul_comm P.card]
    have hpos := card_pos.mpr hp
    by_cases h : b = 0
    · rw [h, mul_zero]
      exact Nat.mul_pos (Nat.sub_pos_of_lt (by nlinarith)) hpos
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : n-1 < n)
        (Nat.pos_of_ne_zero h)) (Nat.mul_div_le _ _)

theorem optimal_nullity (P : Finset ℕ) (hp : P.Nonempty) (rad : ℕ → V → Prop)
    [∀ p, DecidablePred (rad p)] [∀ v, DecidablePred (fun p => rad p v)]
    (hℓ : 3 ≤ ℓ) (edge : ∀ v : V, v ≠ 0 →
       Fintype.card V * #{p ∈ P | rad p v} ≤ 2*ℓ * P.card)
    (n : ℕ) (r : ℕ → ℕ)
    (dim : ∀ p ∈ P, #{v : V | rad p v} = ℓ^(r p))
    (alt : ∀ p ∈ P, ∃ h, n = r p + 2*h) :
    ∃ p ∈ P, r p = n % 2 := by
  have he : 2*ℓ + 1 ≤ ℓ^2 := by nlinarith
  have gain : 2*ℓ ≤ ℓ^2-1 := by omega
  obtain ⟨p,h,k⟩ := small_kernel P hp rad hℓ fun v hv =>
    (edge v hv).trans (Nat.mul_le_mul_right _ gain)
  rw [dim p h] at k
  have lt : r p < 2 := by
    by_contra! e
    exact (not_le.mpr k) (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨_,eq⟩ := alt p h
  exact ⟨p,h,by omega⟩

end Radical

end OddPrimeSelmerLifting.GenusZero
