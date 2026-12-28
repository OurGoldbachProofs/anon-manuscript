import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {X : Type*} (R S : Setoid X)

noncomputable def orbitNumber : ℕ := Nat.card (Quotient R)

def mergeOrbits (h : ∀ x y, R x y → S x y) : Quotient R → Quotient S :=
  Quotient.map id (fun {x y} t => h x y t)

theorem mergeSurjective (h : ∀ x y, R x y → S x y) :
    Function.Surjective (mergeOrbits R S h) := by
  intro z
  induction z using Quotient.inductionOn with
  | h x => exact ⟨Quotient.mk R x, rfl⟩

theorem mergeInjective (h : ∀ x y, R x y → S x y) :
    Function.Injective (mergeOrbits R S h) ↔ ∀ x y, S x y → R x y := by
  constructor
  · intro hi x y hxy
    have e : mergeOrbits R S h (Quotient.mk R x) = mergeOrbits R S h (Quotient.mk R y) :=
      Quotient.sound hxy
    exact Quotient.exact (hi e)
  · intro back a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change Quotient.mk S x = Quotient.mk S y → _
        exact fun e => Quotient.sound (back x y (Quotient.exact e))

end MalleConjectureAndStackyTamagawaSystems
