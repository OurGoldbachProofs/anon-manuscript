import MalleConjectureAndStackyTamagawaSystems.MstExteriorGroup
import MalleConjectureAndStackyTamagawaSystems.MstBrauerCochain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

def hiddenCoordinate (x y : ExteriorGroup) : ZMod 2 := (vectorPart x).1 * (vectorPart y).2.1

theorem hiddenCocycle : normalizedTwoCocycle hiddenCoordinate := by
  refine ⟨fun x => zero_mul _,fun x => mul_zero _,?_⟩
  intro x y z
  simp only [hiddenCoordinate, vectorMul, Prod.fst_add, Prod.snd_add]
  ring

variable {A : Type*} [AddCommGroup A]

def liftedCocycle (ι : ZMod 2 →+ A) (x y : ExteriorGroup) := ι (hiddenCoordinate x y)

theorem liftedNormalized (ι : ZMod 2 →+ A) : normalizedTwoCocycle (liftedCocycle ι) := by
  obtain ⟨h₁,h₂,h₃⟩ := hiddenCocycle
  unfold liftedCocycle
  refine ⟨fun x => by simp only [h₁,map_zero],fun x => by simp only [h₂,map_zero],?_⟩
  intro x y z
  rw [← map_add, h₃, map_add]

end MalleConjectureAndStackyTamagawaSystems
