import MalleConjectureAndStackyTamagawaSystems.MstPrimeOrbits
import MalleConjectureAndStackyTamagawaSystems.MstDiagonalFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- The two embeddings carry the regular sign action, as do the two generators. -/
theorem klunersDiagonal :
    orbitNumber (MulAction.orbitRel (ZMod 3)ˣ ((ZMod 3)ˣ × (ZMod 3)ˣ)) = 2 := by
  let U := (ZMod 3)ˣ
  have h : MulAction.stabilizer U (1 : U) = ⊥ := by
    ext g
    change g * 1 = 1 ↔ g = 1
    rw [mul_one]
  rw [diagonalOrbitNumber (1 : U) (fun z => ⟨z,mul_one z⟩), h]
  exact splitPrimeLabels 3

theorem klunersJump :
    primeLabels 3 ⊤ = 1 ∧
    primeLabels 3 ⊤ < orbitNumber (MulAction.orbitRel (ZMod 3)ˣ ((ZMod 3)ˣ × (ZMod 3)ˣ)) := by
  rw [rationalPrimeLabels, klunersDiagonal]
  decide

theorem evenBaseNoJump (V : Subgroup (ZMod 2)ˣ) : primeLabels 2 V = 1 := by
  have h := primeLabelMass 2 V
  exact Nat.eq_one_of_dvd_one (show primeLabels 2 V ∣ 1 from ⟨_,h.symm⟩)

end MalleConjectureAndStackyTamagawaSystems
