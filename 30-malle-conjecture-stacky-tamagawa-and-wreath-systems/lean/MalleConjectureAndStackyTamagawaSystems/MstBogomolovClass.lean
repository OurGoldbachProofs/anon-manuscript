import MalleConjectureAndStackyTamagawaSystems.MstExteriorRestriction
import MalleConjectureAndStackyTamagawaSystems.MstExteriorObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem nonzeroBogomolov {A : Type*} [AddCommGroup A] (ι : ZMod 2 →+ A) (hi : ι 1 ≠ 0)
    (t : A) (ht : t+t = ι 1) : bogomolovWitness (liftedCocycle ι) :=
  ⟨liftedNormalized ι,noGlobalPrimitive ι hi,localSplitting ι t ht⟩

theorem liftedOrderTwo {A : Type*} [AddCommGroup A] (ι : ZMod 2 →+ A)
    (x y : ExteriorGroup) : liftedCocycle ι x y + liftedCocycle ι x y = 0 := by
  rw [liftedCocycle,← map_add, CharTwo.add_self_eq_zero,map_zero]

end MalleConjectureAndStackyTamagawaSystems
