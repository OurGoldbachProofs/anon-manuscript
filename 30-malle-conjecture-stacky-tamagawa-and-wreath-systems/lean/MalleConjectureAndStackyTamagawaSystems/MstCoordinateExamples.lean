import MalleConjectureAndStackyTamagawaSystems.MstAbelianCriterion
import MalleConjectureAndStackyTamagawaSystems.MstFifthRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

def mixedDyadic (i : Bool) : ℕ := if i then 8 else 2

theorem mixedDyadicJump : abelianLift mixedDyadic 4 2 :=
  factorLift false (show inertiaLift 2 4 2 from ⟨dvd_refl _,1,by decide, by decide⟩)

theorem noMixedQuartic : ¬abelianLift mixedDyadic 4 4 := by
  intro h
  obtain ⟨i,hi⟩ := singleFactorNecessary (t := 1) Nat.prime_two h
  cases i
  · exact (by decide : ¬ 4 ∣ 2) hi.1
  · exact fifthRootsEighthDegree.2.2 (smallerLift hi (by decide))

end MalleConjectureAndStackyTamagawaSystems
