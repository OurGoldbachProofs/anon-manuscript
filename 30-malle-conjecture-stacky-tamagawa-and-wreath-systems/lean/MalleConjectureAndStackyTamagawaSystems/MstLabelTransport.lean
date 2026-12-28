import MalleConjectureAndStackyTamagawaSystems.MstOrbitMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {X Y : Type*} (R : Setoid X) (S : Setoid Y)

theorem relabelOrbits (f : X → Y) (hf : Function.Surjective f)
    (hr : ∀ x y, R x y ↔ S (f x) (f y)) : orbitNumber R = orbitNumber S := by
  let g := Quotient.map (sa := R) (sb := S) f (fun {x y} e => (hr x y).1 e)
  unfold orbitNumber
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change Quotient.mk S (f x) = Quotient.mk S (f y) → _
        exact fun e => Quotient.sound ((hr x y).2 (Quotient.exact e))
  · intro b
    induction b using Quotient.inductionOn with
    | h y =>
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨Quotient.mk R x, rfl⟩

end MalleConjectureAndStackyTamagawaSystems
