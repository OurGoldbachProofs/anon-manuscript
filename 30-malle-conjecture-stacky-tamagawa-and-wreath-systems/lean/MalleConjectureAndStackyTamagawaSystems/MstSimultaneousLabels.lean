import MalleConjectureAndStackyTamagawaSystems.MstCyclicFiber
import MalleConjectureAndStackyTamagawaSystems.MstPrimeOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {I U : Type*} [CommGroup U]

def coloredPower (V : Subgroup U) : Setoid (I × U) :=
  Setoid.comap Prod.fst ⊥ ⊓ Setoid.comap Prod.snd (powerRelation V)

theorem coloredMass (V : Subgroup U) :
    orbitNumber (coloredPower (I := I) V) = Nat.card I * V.index := by
  let f : I × U → I × Quotient (powerRelation (X := U) V) :=
    fun z => (z.1, Quotient.mk _ z.2)
  have hf : Function.Surjective f := by
    rintro ⟨i,z⟩
    induction z using Quotient.inductionOn with
    | h x => exact ⟨(i,x),rfl⟩
  have he : ∀ x y, coloredPower (I := I) V x y ↔ f x = f y := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change i = j ∧ powerRelation V x y ↔ (i,Quotient.mk (powerRelation V) x) =
      (j,Quotient.mk (powerRelation V) y)
    rw [Prod.mk.injEq, Quotient.eq]
  let g := Quotient.lift (s := coloredPower V) f (fun x y => (he x y).1)
  have hg : Function.Bijective g := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | h x =>
        induction b using Quotient.inductionOn with
        | h y => exact fun e => Quotient.sound ((he x y).2 e)
    · intro b
      obtain ⟨z,rfl⟩ := hf b
      exact ⟨Quotient.mk _ z,rfl⟩
  rw [orbitNumber, Nat.card_congr (Equiv.ofBijective _ hg), Nat.card_prod, ← scalarOrbitIndex V]
  rfl

end MalleConjectureAndStackyTamagawaSystems
