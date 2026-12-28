import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

structure CrossData (A B F : Type) where
  out : A → B → F
  back : A → B → F

def Balance (L : CrossData A B F) (x : A → F) (y : B → F) : Prop :=
  ∀ i j, L.out i j * x i = L.back i j * y j

def Rigid (L : CrossData A B F) : Prop :=
  ∀ x y, Balance L x y → x = 0 ∧ y = 0

def flip (L : CrossData A B F) : CrossData B A F :=
  ⟨fun j i => L.back i j,fun j i => L.out i j⟩

theorem rigid_flip (L : CrossData A B F) : Rigid (flip L) ↔ Rigid L := by
  constructor <;> intro h x y e <;> exact (h y x fun i j => (e j i).symm).symm

theorem balance_scale {L : CrossData A B F} {x : A → F} {y : B → F}
    (h : Balance L x y) (z : F) : Balance L (fun i => x i*z) (fun j => y j*z) := by
  intro i j
  rw [← mul_assoc,← mul_assoc,h i j]

end LabuteMildnessAndTameGaloisSystems

end
