import ListEdgeColoringPfaffianAndBurnsideSystems.LecFamilyWalls
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignComplete
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Family

variable {p k : ℕ}

variable {d : ℕ} {B : Type} [Fintype B] (J : B × Bool ≃ Option (Fin d))

/-- Passage from the star-normalized unordered sign to the Pfaffian sign. -/
theorem signed_count (hd : Odd d) :
    Sign.signedCount J (Complete.flags d) = (Sign.flagSign J (Complete.flags d) : ℤ) *
      Rounds.signed (Fin d) := by
  have eq := Complete.ordered_signed J hd
  rw [← Sign.pfaffian_ordered, Sign.pfaffian_count, mul_left_comm] at eq
  have hn : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul]
  exact mul_left_cancel₀ hn eq

theorem pfaffian_signed (R : Type) [CommRing R] (hd : Odd d) :
    (Sign.pfaffian J R (Complete.flags d) ^ d).coeff (Sign.squarefree (Complete.Edge d)) =
      (d.factorial : R) * ((Sign.flagSign J (Complete.flags d) : ℤ) : R) *
        (Rounds.signed (Fin d) : R) := by
  rw [Sign.pfaffian_count, signed_count J hd, Int.cast_mul, mul_assoc]

theorem pfaffian_divisor (hd : Odd d)
    (h : (p : ℤ) ^ k ∣ Rounds.signed (Fin d)) :
    (p : ℤ) ^ (multiplicity p d.factorial + k) ∣
      (Sign.pfaffian J ℤ (Complete.flags d) ^ d).coeff (Sign.squarefree (Complete.Edge d)) := by
  rw [pfaffian_signed J ℤ hd, Int.cast_id, Int.cast_id, pow_add]
  refine mul_dvd_mul (dvd_mul_of_dvd_left ?_ _) h
  rw [← Int.natCast_pow]
  exact Nat.cast_dvd_cast (pow_multiplicity_dvd p _)

theorem dyadic_pfaffian (k : ℕ) (hk : 1 ≤ k)
    (J : B × Bool ≃ Option (Fin (2 ^ k - 1))) :
    (2 : ℤ) ^ (2 ^ k - (k + 1) + (2 ^ (k - 1) - k)) ∣
      (Sign.pfaffian J ℤ (Complete.flags (2 ^ k - 1)) ^ (2 ^ k - 1)).coeff
        (Sign.squarefree (Complete.Edge (2 ^ k - 1))) := by
  have hd : Odd (2 ^ k - 1) := by
    cases k with
    | zero => omega
    | succ k =>
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      rw [Nat.odd_iff, pow_succ]
      omega
  have hv := pfaffian_divisor (p := 2) J hd (dyadic_valuation hk)
  rw [pred_factorial, dyadic_level] at hv
  exact hv

end Lec.Family
