import BergeFulkersonAndCubicMatchingSystems.BfmMazPetersen
import BergeFulkersonAndCubicMatchingSystems.BfmRowSound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

variable {E V A : Type}

def maps (p : E → A) (s : Star E) : Star A := (p s.1,p s.2.1,p s.2.2)

/-- All six bijections between ordered stars. -/
def Reorders (u v : Star A) : Prop :=
  u = v ∨ u = (v.1,v.2.2,v.2.1) ∨ u = (v.2.1,v.1,v.2.2) ∨
  u = (v.2.1,v.2.2,v.1) ∨ u = (v.2.2,v.1,v.2.1) ∨ u = (v.2.2,v.2.1,v.1)

def Three (g : V → Star E) : Prop :=
  ∃ p : E → Fin 3, ∀ v, Reorders (maps p (g v)) (0,1,2)

/-- A star-preserving edge map. No surjectivity condition. -/
def Petersen (g : V → Star E) : Prop :=
  ∃ p : E → Fin 15, ∀ v, ∃ w, Reorders (maps p (g v)) (Maz.ps w)

theorem Reorders.map {u v : Star E} (h : Reorders u v) (p : E → A) :
    Reorders (maps p u) (maps p v) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem Reorders.weight {u v : Star E} (h : Reorders u v) (m : E → Nat) :
    Maz.degree m u = Maz.degree m v := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Maz.degree] <;> omega

theorem threePetersen {g : V → Star E} : Three g → Petersen g := by
  rintro ⟨p,h⟩
  exact ⟨fun e => (![0,4,10] : Fin 3 → Fin 15) (p e), fun v =>
    ⟨0,(h v).map (![0,4,10] : Fin 3 → Fin 15)⟩⟩

theorem petersenBF {g : V → Star E} : Petersen g → BF g := by
  rintro ⟨p,h⟩
  let m := fun (i : Fin 6) (e : Fin 15) => Maz.pTable i e == 1
  have h₁ : ∀ i w, One (m i) (Maz.ps w) := by unfold One; decide +kernel
  have h₂ : ∀ e, Twice m e := by unfold Twice; decide +kernel
  refine ⟨fun i e => m i (p e), fun i v => ?_, fun e => h₂ (p e)⟩
  obtain ⟨w,hv⟩ := h v
  exact (hv.weight (fun j => (m i j).toNat)).trans (h₁ i w)

theorem threeBF {g : V → Star E} (h : Three g) : BF g := petersenBF (threePetersen h)

theorem starLine {v : Star (Fin 15)} {w : Fin 10} (h : Reorders v (Maz.ps w)) :
    Line v.1.val v.2.1.val v.2.2.val := by
  have all : ∀ j, let t := Maz.ps j
                  let a := t.1.val
                  let b := t.2.1.val
                  let c := t.2.2.val
                  Line a b c ∧ Line a c b ∧ Line b a c ∧ Line b c a ∧ Line c a b ∧ Line c b a := by
    unfold Line
    decide +kernel
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (all w).1
  · exact (all w).2.1
  · exact (all w).2.2.1
  · exact (all w).2.2.2.1
  · exact (all w).2.2.2.2.1
  · exact (all w).2.2.2.2.2

end Bfm
