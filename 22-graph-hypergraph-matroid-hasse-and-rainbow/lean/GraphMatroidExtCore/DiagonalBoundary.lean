import GraphMatroidExtCore.ParityComplexity

namespace GraphMatroidExt
open Matrix Finset
variable {J V : Type*} (F : Formula J V)

abbrev Switch := Fin 2 × Pairs F

def occurrence (i : Switch F) : Slot J :=
  if i.1 = 0 then i.2.val.1 else i.2.val.2

def representative (u : Slot J) : Switch F :=
  (0,⟨(u,(u.1,u.2+1)),Or.inl ⟨rfl,show u.2 ≠ u.2+1 by
    exact (by decide : ∀ r : Fin 3, r ≠ r+1) _⟩⟩)

variable [DecidableEq (Pairs F)] [Fintype (Pairs F)]

def selectRow (u : Slot J) : Switch F → B := Pi.single (representative F u) 1

def linearRows : Matrix (Switch F ⊕ J) (Switch F) B :=
  of fun r => Sum.elim (fun i => Pi.single i 1 - selectRow F (occurrence F i))
    (fun j => ∑ a, selectRow F (j,a)) r

def rightHand : Switch F ⊕ J → B := Sum.elim (fun _ => 0) (fun _ => 1)

theorem equationCopies (x : Switch F → B) :
    linearRows F *ᵥ x = rightHand F ↔ (∃ y, oddRows y ∧ copies F y x) := by
  have hleft (i : Switch F) :
      (linearRows F *ᵥ x) (.inl i) = x i - x (representative F (occurrence F i)) := by
    change (Pi.single i (1 : B) - selectRow F (occurrence F i)) ⬝ᵥ x = _
    rw [sub_dotProduct,selectRow,single_dotProduct,single_dotProduct,one_mul,one_mul]
  have hright (j : J) :
      (linearRows F *ᵥ x) (.inr j) = ∑ a, x (representative F (j,a)) := by
    change (∑ a, selectRow F (j,a)) ⬝ᵥ x = _
    simp only [sum_dotProduct,selectRow,single_dotProduct,one_mul]
  constructor
  · intro h
    refine ⟨fun u => x (representative F u), fun j => ?_, fun e => ?_⟩
    · rw [← hright,h]
      rfl
    · have he (i : Switch F) : x i = x (representative F (occurrence F i)) := by
        rw [← sub_eq_zero, ← hleft,h]
        rfl
      exact ⟨he (0,e),he (1,e)⟩
  · rintro ⟨y,ho,hc⟩
    have he (i : Switch F) : x i = y (occurrence F i) := by
      rcases i with ⟨k,e⟩
      fin_cases k
      · exact (hc e).1
      · exact (hc e).2
    have hr (u : Slot J) : x (representative F u) = y u := he (representative F u)
    funext r
    cases r with
    | inl i => rw [hleft,hr,he,sub_self]; rfl
    | inr j =>
      rw [hright]
      simp_rw [hr]
      exact ho j

theorem satLinear :
    Sat F ↔ ∃ x : Switch F → B, linearRows F *ᵥ x = rightHand F ∧
      (conflictMatrix F 0 + diagonal x).det ≠ 0 := by
  simp_rw [equationCopies, ← diagonalForm]
  exact satToDiagonal F

end GraphMatroidExt
