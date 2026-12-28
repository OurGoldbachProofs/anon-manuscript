import LabuteMildnessAndTameGaloisSystems.LmtRealHubs
import LabuteMildnessAndTameGaloisSystems.LmtSignClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def linkHub [DecidableEq F] [DecidableEq A] (f : A → F) (a : A) : A → Bool → F :=
  fun i j => if j then (if f i = 0 ∨ i = a then 1 else 0) else f i

theorem connected_hub [DecidableEq F] [DecidableEq A] (f : A → F) (a : A) (ha : f a ≠ 0) :
    ConnectedCut (linkHub f a) := by
  classical
  intro x y e i j
  have k (t : Bool) : x a = y t := e a t (by cases t <;> simp [linkHub,ha])
  have r : ∃ t, x i = y t := by
    by_cases hi : f i = 0
    · exact ⟨true,e i true (by simp [linkHub,hi])⟩
    · exact ⟨false,e i false (by simp [linkHub,hi])⟩
  obtain ⟨t,ht⟩ := r
  exact ht.trans ((k t).symm.trans (k j))

theorem real_one [DecidableEq F] [DecidableEq A] (f : A → F) (a b : A) (ne : b ≠ a)
    (ha : f a ≠ 0) (hb : f b ≠ 0) (S : A → Bool → F) (h : S b true ≠ 0) :
    RealRigid (linkHub f a) S :=
  sign_forces (connected_hub f a ha) (by simp [linkHub,hb,ne]) h

end LabuteMildnessAndTameGaloisSystems

end
