import ListEdgeColoringPfaffianAndBurnsideSystems.LecTwicePrime
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathUnit
import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceSignConstant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers


variable {p : ℕ} [Fact p.Prime]

def stripped (p : ℕ) : ℕ := (p - 1).factorial * (p + 1).ascFactorial (p - 1)

theorem two_layer_factorial :
    (2 * p - 1).factorial = p * stripped p := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [show 2 * p - 1 = p + (p - 1) by omega, ← Nat.factorial_mul_ascFactorial,
    stripped, ← mul_assoc, Nat.mul_factorial_pred hp.ne']

theorem stripped_unit : (stripped p : ZMod p) = 1 := by
  have h : ((p+1).ascFactorial (p-1) : ZMod p) = ((p-1).factorial : ZMod p) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod, Nat.cast_prod]
    simp [add_comm]
  rw [stripped, Nat.cast_mul, h, ZMod.wilsons_lemma]
  simp

theorem mass_explicit (ho : Odd p) :
    (massUnit p : ZMod p) = ((Equiv.Perm.sign (reverseLayers p) : ℤ) : ZMod p) := by
  simp [massUnit, Cyclic.starter_square ho]
  ring

/-- The sign is in the normalized row convention of Rounds. -/
theorem residue_two_layers (ho : Odd p) :
    (p : ℤ)^2 ∣ Rounds.signed (Fin (2 * p - 1)) -
      (p : ℤ) * (-1) ^ ((p - 1) / 2 + 1) := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  obtain ⟨z,hz⟩ := (exact_unordered ho).1
  have h := congruence ho
  rw [board_sum, two_layer_factorial, Nat.cast_mul, hz] at h
  have hd : (p : ℤ) ∣ massUnit p - (stripped p : ℤ) * z := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hp)).mp
    rw [← pow_succ]
    convert h using 1
    ring
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    stripped_unit, one_mul, mass_explicit ho, reverseLayers_sign ho, sub_eq_zero] at hd
  rw [hz, ← mul_sub, pow_two]
  apply mul_dvd_mul_left
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_sub, sub_eq_zero, ← hd]
  simp

end Lec.Layers

