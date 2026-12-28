import LabuteMildnessAndTameGaloisSystems.LmtCodeCancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type} {w : A → ℕ} {W : J → List A}

def edges {B : Type} (u : J → A) (v : J → B) (i : J) : List (A ⊕ B) :=
  [.inl (u i),.inr (v i)]

theorem bipartite_words {B : Type} {u : J → A} {v : J → B}
    (hin : Function.Injective fun i => (u i,v i)) :
    Separated (edges u v) := by
  refine ⟨fun i h => (by cases h),?_⟩
  intro i j z a b h
  cases a with
  | nil =>
    simp [edges] at h
    exact Or.inl ⟨rfl,hin (Prod.ext h.1 h.2.1)⟩
  | cons x t =>
    cases t with
    | nil => simp [edges] at h
    | cons y s =>
      simp [edges] at h
      exact Or.inr ⟨s, by rw [← h.1,← h.2.1]; rfl⟩

theorem distinct_pairs {B : Type} {u : J → A} {v : J → B}
    (hs : Separated (edges u v)) : Function.Injective fun i => (u i,v i) := by
  intro i j e
  have he : u i = u j ∧ v i = v j := Prod.mk.inj e
  exact code_injective hs (by rw [edges,edges,he.1,he.2])

end LabuteMildnessAndTameGaloisSystems

end
