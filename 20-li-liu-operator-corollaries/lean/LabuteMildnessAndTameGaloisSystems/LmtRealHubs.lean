import LabuteMildnessAndTameGaloisSystems.LmtRealRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def doubleStar (F : Type) [Field F] [DecidableEq A] (a : A) : A → Bool → F :=
  fun i j => if j = false ∨ i = a then 1 else 0

theorem connected_star [DecidableEq A] (a : A) : ConnectedCut (doubleStar F a) := by
  intro x y e i j
  have h (u : A) := e u false (by simp [doubleStar])
  have k := e a j (by simp [doubleStar])
  exact (h i).trans ((h a).symm.trans k)

theorem real_two [DecidableEq A] (a b : A) (ne : b ≠ a)
    (S : A → Bool → F) (h : S b true ≠ 0) :
    RealRigid (doubleStar F a) S :=
  sign_forces (connected_star a) (by simp [doubleStar,ne]) h

theorem star_unsigned [DecidableEq A] (a : A) : ¬ RealRigid (doubleStar F a) 0 := by
  intro h
  exact one_ne_zero (α := F) (h 0 0 1 (by intro i j; simp)).1

end LabuteMildnessAndTameGaloisSystems

end
