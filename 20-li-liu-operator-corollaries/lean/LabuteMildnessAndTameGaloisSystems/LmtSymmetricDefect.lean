import LabuteMildnessAndTameGaloisSystems.LmtCutSystem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def symmetricData (L : A → B → F) : CrossData A B F := ⟨L,L⟩

theorem reciprocity_dependency [Nonempty A] (L : A → B → F) :
    ¬ Rigid (symmetricData L) := by
  intro h
  have v := (h 1 1 (fun i j => rfl)).1
  obtain ⟨i⟩ := ‹Nonempty A›
  exact one_ne_zero (α := F) (congrFun v i)

theorem skew_dependency [Nonempty A] (L : A → B → F) :
    ¬ Rigid (⟨L,fun i j => -L i j⟩ : CrossData A B F) := by
  intro h
  have v := (h 1 (-1) (by intro i j; simp)).1
  obtain ⟨i⟩ := ‹Nonempty A›
  exact one_ne_zero (α := F) (congrFun v i)

end LabuteMildnessAndTameGaloisSystems

end
