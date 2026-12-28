import BostonMarkinMinimalRamificationLifting.BmrCubeWindows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

def supportTuple {d : ℕ} (q : Fin d → ℕ) : Index d → ℕ
  | none => 113
  | some none => 2
  | some (some i) => q i

theorem support_good {d : ℕ} {q : Fin d → ℕ} (h : window d q) :
    GoodSupport (supportTuple q) := by
  refine ⟨?_,rfl,rfl,fun i => ⟨(h i).1,(h i).2.1⟩⟩
  have hi := (ordered_window h).injective
  have hl := window_lower h
  rintro (_|(_|i)) (_|(_|j)) he <;> simp_all only [supportTuple, Option.some.injEq,
    Function.Injective] <;> first | exact hi he | have := hl i; omega | have := hl j; omega | omega

theorem support_small {d : ℕ} {q : Fin d → ℕ} (h : window d q) (i : Index d) :
    supportTuple q i < (d+5)^3 := by
  have ht := Nat.pow_le_pow_left (show 5 ≤ d+5 by omega) 3
  rcases i with _|(_|j)
  · exact lt_of_lt_of_le (by decide : 113 < 5^3) ht
  · exact lt_of_lt_of_le (by decide : 2 < 5^3) ht
  · exact window_upper h j

end BostonMarkinMinimalRamificationLifting

end
