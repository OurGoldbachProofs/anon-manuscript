module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem initial_range {k : ℕ} (hk : k ≤ 128) : Good 3 2 k := by
  have h : ∀ i : Fin 129, 3 ^ i.val % 2 ^ i.val + 3 ^ i.val / 2 ^ i.val ≤ 2 ^ i.val := by
    decide +kernel
  exact h ⟨k, by omega⟩

theorem five_halves : ¬ Good 5 2 1 ∧ ¬ Good 5 2 2 := by
  unfold Good quo
  decide

theorem beyond_boundary {u v k : ℕ} (hv : 0 < v) (hu : v ^ 2 < u)
    (hk : v ^ k ≤ u ^ k - (v ^ 2) ^ k) : ¬ Good u v k := by
  have h : (v ^ k + 1) * v ^ k ≤ u ^ k := by
    rw [add_mul, one_mul, ← sq, pow_right_comm]
    have := Nat.pow_le_pow_left hu.le k
    omega
  have ht : v ^ k + 1 ≤ u ^ k / v ^ k := (Nat.le_div_iff_mul_le (pow_pos hv k)).mpr h
  exact fun he => (Nat.not_lt_of_ge ((Nat.le_add_left _ _).trans he)) ht

end Iwm
