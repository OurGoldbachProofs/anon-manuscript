import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {m d : ℕ}

theorem label_power (v : Places d → ZMod 4) :
    (Multiplicative.ofAdd v) ^ 4 = 1 := by
  apply Multiplicative.toAdd.injective
  change (Multiplicative.ofAdd v ^ (2+2:ℕ)).toAdd = _
  rw [pow_add, pow_two]
  change (v + v) + (v + v) = 0
  ext i
  change (v i + v i) + (v i + v i) = 0
  have h : (4:ZMod 4) = 0 := by decide
  linear_combination v i * h

theorem tame_mark {c : ℕ} (i : Places d) (hi : i ≠ some none) :
    (toMarks (inertia c m i)) ^ 4 = 1 := by
  have eq : toMarks (inertia c m i) =
      (Multiplicative.ofAdd (Pi.single i (1:ZMod 4)),
       Multiplicative.ofAdd (if i = some none then 1 else 0 : ZMod (2^m))) := rfl
  simp only [eq, hi, ↓reduceIte]
  apply Prod.ext
  · exact label_power _
  · exact one_pow 4

theorem mark_fixed (v : Markings m d) (hv : v^4 = 1) (w : Markings m d)
    (q : ℕ) (hq : q % 4 = 1) : w * v * w⁻¹ = v^q := by
  rw [mul_comm w v, mul_inv_cancel_right]
  conv => rhs; rw [← Nat.mod_add_div q 4, hq, pow_add, pow_mul, hv, one_pow, mul_one, pow_one]

end BostonMarkinMinimalRamificationLifting

end
