import BostonMarkinMinimalRamificationLifting.BmrAffineLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c : ℕ}

def shift (t : ZMod (4^c)) : Rotor c := ⟨t,0⟩

def wheel (c : ℕ) : Rotor c := ⟨0,1⟩

theorem shift_mul (a b : ZMod (4^c)) : shift a * shift b = shift (a+b) := by
  change rotorMul _ _ = _
  simp [shift, rotorMul]

theorem shift_zero : shift (0 : ZMod (4^c)) = 1 := rfl

theorem shift_pow (a : ZMod (4^c)) (n : ℕ) : shift a ^ n = shift ((n : ZMod (4^c)) * a) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [pow_succ, ih, shift_mul, Nat.cast_succ, add_mul, one_mul]

theorem shift_eq_one (a : ZMod (4^c)) : shift a = 1 ↔ a = 0 := by
  exact ⟨fun h => congrArg Rotor.t h, fun h => h ▸ shift_zero⟩

end BostonMarkinMinimalRamificationLifting

end
