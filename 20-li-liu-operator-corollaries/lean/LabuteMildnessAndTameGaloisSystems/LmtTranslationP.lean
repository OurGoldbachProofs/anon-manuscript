import LabuteMildnessAndTameGaloisSystems.LmtDilation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c : ℕ}

def shift (t : ZMod (p^c)) : Rotor p c := ⟨t,0⟩

def wheel (p c : ℕ) : Rotor p c := ⟨0,1⟩

theorem shift_mul (a b : ZMod (p^c)) : shift a * shift b = shift (a+b) := by
  change rotorMul _ _ = _
  simp [shift, rotorMul]

theorem shift_zero : shift (0 : ZMod (p^c)) = 1 := rfl

theorem shift_pow (a : ZMod (p^c)) (n : ℕ) : shift a ^ n = shift ((n : ZMod (p^c)) * a) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [pow_succ, ih, shift_mul, Nat.cast_succ, add_mul, one_mul]

theorem shift_eq_one (a : ZMod (p^c)) : shift a = 1 ↔ a = 0 := by
  exact ⟨fun h => congrArg Rotor.t h, fun h => h ▸ shift_zero⟩

end LabuteMildnessAndTameGaloisSystems

end
