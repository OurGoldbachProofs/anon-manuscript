import ListEdgeColoringPfaffianAndBurnsideSystems.LecFamilyValuation
import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiWall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Family

variable {p k : ℕ}

/-! In all signed sums below the parameter of Fin is the degree. Thus
Fin (q-2), Fin (2q-1) and Fin q describe orders q-1, 2q and q+1. -/

theorem dyadic_valuation (hk : 1 ≤ k) :
    (2 : ℤ) ^ (2 ^ (k - 1) - k) ∣ Rounds.signed (Fin (2 ^ k - 1)) := by
  cases k with
  | zero => omega
  | succ n =>
    have hh : 2 * (2 ^ n - 1) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
    have h := signed_power 2 hh
    rw [pred_factorial, dyadic_level] at h
    exact h

theorem dyadic_even (hk : 3 ≤ k) : (2 : ℤ) ∣ Rounds.signed (Fin (2 ^ k - 1)) := by
  have h8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h := signed_factorial (n := 2 ^ k - 1) (a := 2) (by omega)
  exact h

theorem dyadic_small_orders :
    (2 : ℤ) ∣ Rounds.signed (Fin 7) ∧
    (2 : ℤ)^4 ∣ Rounds.signed (Fin 15) ∧
    (2 : ℤ)^11 ∣ Rounds.signed (Fin 31) ∧
    (2 : ℤ)^26 ∣ Rounds.signed (Fin 63) :=
  ⟨dyadic_even (k := 3) (by decide), dyadic_valuation (k := 4) (by decide),
    dyadic_valuation (k := 5) (by decide), dyadic_valuation (k := 6) (by decide)⟩

variable [Fact p.Prime]

theorem minus_valuation (ho : Odd p) (k : ℕ) :
    (p : ℤ) ^ halfLevel p k ∣ Rounds.signed (Fin (p ^ k - 2)) := by
  have he := half_double ho k
  have h : 2 * (half p k - 1) ≤ p ^ k - 2 := by omega
  rw [← half_pred_factorial ho k]
  exact signed_power p h

theorem plus_valuation (ho : Odd p) (k : ℕ) :
    (p : ℤ) ^ halfLevel p k ∣ Rounds.signed (Fin (p ^ k)) := by
  have he := half_double ho k
  have h : 2 * half p k ≤ p ^ k := by omega
  rw [← half_factorial ho k]
  exact signed_power p h

theorem twice_valuation (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (p : ℤ) ^ level p k ∣ Rounds.signed (Fin (2 * p ^ k - 1)) := by
  have h : 2 * (p ^ k - 1) ≤ 2 * p ^ k - 1 := by omega
  rw [← pred_factorial p k]
  exact signed_power p h

theorem twice_order_dvd (ho : Odd p) (hk : 1 ≤ k) :
    ((p ^ k : ℕ) : ℤ) ∣ Rounds.signed (Fin (2 * p ^ k - 1)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have gt : 1 < p ^ k := Nat.one_lt_pow (by omega) hp
  apply Rounds.odd_dvd ho.pow
  rw [Fintype.card_fin]
  omega

theorem three_orders (ho : Odd p) (hk : 2 ≤ k) :
    (p : ℤ) ∣ Rounds.signed (Fin (p ^ k - 2)) ∧
    (p : ℤ) ∣ Rounds.signed (Fin (2 * p ^ k - 1)) ∧
    (p : ℤ) ∣ Rounds.signed (Fin (p ^ k)) := by
  have hp := (Fact.out : p.Prime).two_le
  have h3 : 3 ≤ p := by have := Nat.odd_iff.mp ho; omega
  have hb := Nat.mul_le_mul_left p h3
  have hs := Nat.pow_le_pow_right (by omega : 0 < p) hk
  rw [pow_two] at hs
  refine ⟨Rounds.odd_dvd ho ?_, Rounds.odd_dvd ho ?_, Rounds.odd_dvd ho ?_⟩ <;>
    rw [Fintype.card_fin] <;> omega

end Lec.Family
