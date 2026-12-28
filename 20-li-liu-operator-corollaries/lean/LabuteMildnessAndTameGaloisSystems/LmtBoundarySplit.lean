import LabuteMildnessAndTameGaloisSystems.LmtAvoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

def Boundary (W : J → List A) (s : List A) : Prop :=
  Normal W s.tail

theorem normal_boundary {W : J → List A} {s : List A}
    (h : Normal W s) : Boundary W s := by
  cases s with
  | nil => exact h
  | cons a s => exact normal_tail [a] h

theorem relation_boundary {W : J → List A} (hs : Separated W) (i : J)
    {s : List A} (h : Normal W s) : Boundary W (W i ++ s) := by
  cases e : W i with
  | nil => exact (hs.1 i e).elim
  | cons a t => exact suffix_clean hs e h

theorem first_defect {W : J → List A} {s : List A}
    (hs : Separated W) (h : Boundary W s) (bad : ¬ Normal W s) :
    ∃ i t, s = W i ++ t ∧ Normal W t := by
  unfold Normal at bad
  push Not at bad
  obtain ⟨i,a,b,rfl⟩ := bad
  cases a with
  | nil =>
    refine ⟨i,b,rfl,?_⟩
    cases e : W i with
    | nil => exact (hs.1 i e).elim
    | cons x t =>
      rw [e] at h
      exact normal_tail t h
  | cons x t => exact (h i t b rfl).elim

end LabuteMildnessAndTameGaloisSystems

end
