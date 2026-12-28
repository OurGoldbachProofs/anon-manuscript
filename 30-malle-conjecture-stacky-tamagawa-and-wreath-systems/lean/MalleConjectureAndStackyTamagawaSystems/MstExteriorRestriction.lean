import MalleConjectureAndStackyTamagawaSystems.MstCommutingProjection
import MalleConjectureAndStackyTamagawaSystems.MstExteriorCocycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {A : Type*} [AddCommGroup A]

theorem bitCases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide +kernel : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

def localPrimitive (t : A) (x : ExteriorGroup) : A :=
  if hiddenCoordinate x x = 0 then 0 else t

theorem restrictedPrimitive (ι : ZMod 2 →+ A) (t : A) (ht : t+t = ι 1)
    (x y : ExteriorGroup) (h : x*y = y*x) :
    liftedCocycle ι x y = localPrimitive t x + localPrimitive t y - localPrimitive t (x*y) := by
  unfold liftedCocycle localPrimitive hiddenCoordinate
  rw [vectorMul]
  rcases commutingProjection x y h with he|he|he
  · simp [he]
  · simp [he]
  · rw [he, squareVector]
    rcases bitCases ((vectorPart y).1 * (vectorPart y).2.1) with hb|hb <;> simp [hb,ht]

theorem localSplitting (ι : ZMod 2 →+ A) (t : A) (ht : t+t = ι 1)
    (s : Set ExteriorGroup) (hs : ∀ x ∈ s, ∀ y ∈ s, x*y = y*x) :
    coboundaryOn (liftedCocycle ι) s :=
  ⟨localPrimitive t,fun x hx y hy => restrictedPrimitive ι t ht x y (hs x hx y hy)⟩

end MalleConjectureAndStackyTamagawaSystems
