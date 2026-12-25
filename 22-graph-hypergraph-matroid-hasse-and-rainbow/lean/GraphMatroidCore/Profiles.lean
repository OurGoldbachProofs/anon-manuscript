import GraphMatroidCore.Composite
import GraphMatroidCore.Transversal
import Mathlib.Data.ZMod.Basic

namespace GraphMatroid
open Function Finset

variable {G : Type*} [AddCommGroup G] [Finite G]

def profile (S : Set (G →+ G)) (F : Finset (G →+ G)) (f : G → G) :=
  Rainbow S f ∧ ∀ a ∈ F, ¬ Injective (fun x => f x + a x)

theorem forbiddenCount [IsAddCyclic G] (hn : ¬ (Nat.card G).Prime) (h4 : Nat.card G ≠ 4)
    (F : Finset (G →+ G)) (S : Set (G →+ G)) :
    Nat.card G ^ 2 ∣ Nat.card {f // profile S F f} := by
  classical
  induction F using Finset.induction_on generalizing S with
  | empty =>
    simpa only [profile, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      using compositeSquare S hn h4
  | @insert a F ha ih =>
    let X := {f // profile S F f}
    let P := fun f : X => Injective fun x => f.val x + a x
    have plus : {f : X // P f} ≃ {f // profile (insert a S) F f} := {
      toFun := fun f => ⟨f.val.val, ⟨fun b hb => by
        rcases hb with rfl | hb
        · exact f.property
        · exact f.val.property.1 b hb, f.val.property.2⟩⟩
      invFun := fun f => ⟨⟨f.val, ⟨fun b hb => f.property.1 b (Or.inr hb),
        f.property.2⟩⟩, f.property.1 a (Or.inl rfl)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have minus : {f : X // ¬ P f} ≃ {f // profile S (insert a F) f} := {
      toFun := fun f => ⟨f.val.val, f.val.property.1, fun b hb => by
        rcases mem_insert.mp hb with rfl | hb
        · exact f.property
        · exact f.val.property.2 b hb⟩
      invFun := fun f => ⟨⟨f.val, f.property.1, fun b hb =>
        f.property.2 b (mem_insert_of_mem hb)⟩, f.property.2 a (mem_insert_self _ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have h := ih S
    rw [splitCount X P, Nat.card_congr plus, Nat.card_congr minus] at h
    exact (Nat.dvd_add_right (ih _)).mp h

theorem singletonCount :
    Nat.card {f // Rainbow ({0} : Set (G →+ G)) f} = (Nat.card G).factorial := by
  classical
  let E : {f // Rainbow ({0} : Set (G →+ G)) f} ≃ Equiv.Perm G := {
    toFun f := Equiv.ofBijective f.val (by
      have hi : Injective f.val := by simpa using f.property 0 rfl
      exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩)
    invFun a := ⟨a, fun s hs => by
      have e : s = 0 := hs
      simpa [e] using a.injective⟩
    left_inv _ := rfl
    right_inv _ := Equiv.ext (fun _ => rfl) }
  let _ := Fintype.ofFinite G
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]

theorem fourException :
    ¬ Nat.card (ZMod 4) ^ 2 ∣
      Nat.card {f // Rainbow ({0} : Set (ZMod 4 →+ ZMod 4)) f} := by
  rw [singletonCount, Nat.card_zmod]
  decide

theorem primeException :
    ¬ Nat.card (ZMod 3) ^ 2 ∣
      Nat.card {f // Rainbow ({0} : Set (ZMod 3 →+ ZMod 3)) f} := by
  rw [singletonCount, Nat.card_zmod]
  decide

end GraphMatroid
