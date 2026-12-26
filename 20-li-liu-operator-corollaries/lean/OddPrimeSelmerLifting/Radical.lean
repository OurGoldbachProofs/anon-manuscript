import OddPrimeSelmerLifting.Descent
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Finset
namespace Radical

/-- Restrict the cup primitive to the character kernel. If two group
elements have coordinate vectors u and v, the central shift of their
commutator is the alternating minor (with this differential convention). -/
theorem commutator {G : Type} [Group G] (x y h : G → ZMod 3)
    (hx : ∀ a b, x (a*b) = x a + x b)
    (dh : ∀ a b, h (a*b) = h a + h b - x a * y b)
    (a b : G) :
    h (a*b*(b*a)⁻¹) = x b * y a - x a * y b := by
  have eq : x (a*b*(b*a)⁻¹) = 0 := by
    rw [hx, hx, add_comm (x a), ← hx, ← hx, mul_inv_cancel]
    have := hx 1 1
    simpa using this.symm
  have e := dh (a*b*(b*a)⁻¹) (b*a)
  rw [inv_mul_cancel_right, eq, zero_mul, sub_zero, dh a b, dh b a] at e
  rw [eq_sub_of_add_eq e.symm]
  ring

/-- Controlling each individual radical event suffices. No joint
equidistribution of all upper triangular entries is assumed. -/
theorem small_kernel {V : Type} [Fintype V] [Zero V] (P : Finset ℕ)
    (hp : P.Nonempty) (rad : ℕ → V → Prop) [∀ p, DecidablePred (rad p)]
    [∀ v, DecidablePred (fun p => rad p v)]
    (edge : ∀ v : V, v ≠ 0 →
       Fintype.card V * #{p ∈ P | rad p v} ≤ 6 * P.card) :
    ∃ p ∈ P, #{v : V | rad p v} < 9 := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have total :
      (∑ p ∈ P, #{v : V | rad p v}) = ∑ v : V, #{p ∈ P | rad p v} := by
    have cnt {T : Type} (S : Finset T) (f : T → Prop) [DecidablePred f] :
        #{x ∈ S | f x} = ∑ x ∈ S, if f x then 1 else 0 := by
      simp only [sum_boole,Nat.cast_id]
    simp only [cnt]
    rw [sum_comm]
  have bound : n * (∑ v : V, #{p ∈ P | rad p v}) ≤
      ∑ v : V, (6*P.card + if v = 0 then n*P.card else 0) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    by_cases hv : v = 0
    · rw [ite_eq_left hv]
      exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hv, add_zero]
      exact edge v hv
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_eq', mem_univ,
    ↓reduceIte] at bound
  by_contra! h
  have hl : P.card * 9 ≤ ∑ p ∈ P, #{v : V | rad p v} := by
    simpa using (sum_le_sum (s := P) (f := fun _ => 9)
      (g := fun p => #{v : V | rad p v}) h)
  rw [total] at hl
  have he := (Nat.mul_le_mul_left n hl).trans bound
  change n * (P.card * 9) ≤ n * (6 * P.card) + n * P.card at he
  rw [← Nat.mul_add] at he
  have := Nat.le_of_mul_le_mul_left he hn
  have := card_pos.mpr hp
  omega

theorem optimal_nullity {V : Type} [Fintype V] [Zero V] (P : Finset ℕ)
    (hp : P.Nonempty) (rad : ℕ → V → Prop) [∀ p, DecidablePred (rad p)]
    [∀ v, DecidablePred (fun p => rad p v)]
    (edge : ∀ v : V, v ≠ 0 →
       Fintype.card V * #{p ∈ P | rad p v} ≤ 6 * P.card)
    (n : ℕ) (r : ℕ → ℕ)
    (dim : ∀ p ∈ P, #{v : V | rad p v} = 3^(r p))
    (alt : ∀ p ∈ P, ∃ h, n = r p + 2*h) :
    ∃ p ∈ P, r p = n % 2 := by
  obtain ⟨p, h, k⟩ := small_kernel P hp rad edge
  rw [dim p h] at k
  have lt : r p < 2 := by
    by_contra! he
    have u : (3:ℕ)^2 ≤ 3^(r p) := Nat.pow_le_pow_right (by decide) he
    omega
  obtain ⟨_,eq⟩ := alt p h
  exact ⟨p,h,by omega⟩

end Radical

end OddPrimeSelmerLifting
