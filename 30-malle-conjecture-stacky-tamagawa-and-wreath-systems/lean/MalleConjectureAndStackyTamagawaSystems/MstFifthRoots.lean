import MalleConjectureAndStackyTamagawaSystems.MstDyadicObstruction
import MalleConjectureAndStackyTamagawaSystems.MstFormalGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem fifthRootsEighthDegree :
    Nat.gcd 8 (5 - 1) = 4 ∧ liftMaximum 8 (5 - 1) = 1 ∧ ¬inertiaLift 8 (5 - 1) 2 := by
  have h : liftMaximum 8 (5 - 1) = 1 := dyadicCollapse (a := 2) (b := 3) (by decide)
  rw [allLiftDegrees (by decide : 0 < 8), h]
  decide

theorem thirdRootsFourthDegree : liftMaximum 4 (3 - 1) = 1 ∧ Nat.gcd 4 (3 - 1) = 2 :=
  ⟨dyadicCollapse (a := 1) (b := 2) (by decide),rfl⟩

theorem thirdRootsQuadratic : liftMaximum 2 (3 - 1) = 2 :=
  fullRetention (by decide) (by decide)

theorem mixedRetention : liftMaximum 24 (13 - 1) = 3 ∧ Nat.gcd 24 (13 - 1) = 12 := by
  decide

end MalleConjectureAndStackyTamagawaSystems
