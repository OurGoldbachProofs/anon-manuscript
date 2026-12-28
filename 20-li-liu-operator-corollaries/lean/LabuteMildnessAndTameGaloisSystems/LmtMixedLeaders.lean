import LabuteMildnessAndTameGaloisSystems.LmtAnick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

def mixedLeaders (f g : J → A) (a : A) (j : Option J) : List (Option A) :=
  j.elim [none,some a] (fun i => [none,some (f i),some (g i)])

theorem mixed_separated (f g : J → A) (a : A) (h : ∀ j, f j ≠ a)
    (e : Function.Injective fun j => (f j,g j)) : Separated (mixedLeaders f g a) := by
  refine ⟨fun i => by cases i <;> simp [mixedLeaders],?_⟩
  intro i j z u v d
  cases u with
  | nil =>
    cases i <;> cases j <;> simp [mixedLeaders] at d ⊢
    · exact (h _ d.1.symm).elim
    · exact (h _ d.1).elim
    · exact e (Prod.ext d.1 d.2.1)
  | cons x u =>
    cases u with
    | nil => cases i <;> cases j <;> simp [mixedLeaders] at d
    | cons y u =>
      right
      cases i with
      | none =>
        refine ⟨u,?_⟩
        simp [mixedLeaders] at d
        rw [← d.1,← d.2.1]
        rfl
      | some i =>
        cases u with
        | nil => cases j <;> simp [mixedLeaders] at d
        | cons w u =>
          refine ⟨u,?_⟩
          simp [mixedLeaders] at d
          rw [← d.1,← d.2.1,← d.2.2.1]
          rfl

theorem mixed_anick [Fintype A] [Fintype J] {D K : Type} [Fintype D] [Field K]
    (f g : J → A) (a : A) (h : ∀ j, f j ≠ a)
    (e : Function.Injective fun j => (f j,g j))
    (w : Option A → ℕ) (hw : ∀ x, 0 < w x) (R : System (mixedLeaders f g a) w D K) :
    StronglyFree R :=
  anick_criterion R (mixed_separated f g a h e) hw

end LabuteMildnessAndTameGaloisSystems

end
