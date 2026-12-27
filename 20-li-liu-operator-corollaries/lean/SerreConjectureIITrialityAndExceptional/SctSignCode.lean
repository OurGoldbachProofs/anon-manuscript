import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Two

abbrev Binary := Fin 2 × Fin 2 × Fin 2
abbrev Letter := Fin 7

def encode (v : Binary) : Letter → Fin 2 :=
  let a := v.1
  let b := v.2.1
  let c := v.2.2
  ![a,b,c,a+b,a+c,b+c,a+b+c]

def sign (v : Binary) (i : Letter) : ℤ := if encode v i = 0 then 1 else -1

theorem multiply : ∀ v w i, sign (v+w) i = sign v i * sign w i := by decide +kernel

theorem separate : ∀ i j : Letter, i ≠ j → ∃ v, sign v i ≠ sign v j := by decide +kernel

theorem detOne : ∀ v, (∏ i, sign v i) = 1 := by
  intro v
  simp only [Fin.prod_univ_succ]
  revert v
  decide +kernel

theorem inject : ∀ v w : Binary, (∀ i, sign v i = sign w i) → v = w := by decide +kernel

theorem alternatives : ∀ v i, sign v i = 1 ∨ sign v i = -1 := by decide

end SerreConjectureIITrialityAndExceptional.Two
