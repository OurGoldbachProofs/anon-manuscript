import LabuteMildnessAndTameGaloisSystems.LmtWordDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A : Type}

def DegreeLex (w : A → ℕ) (lt : List A → List A → Prop) (s t : List A) :=
  weight w s < weight w t ∨ weight w s = weight w t ∧ lt s t

theorem degree_lex_context (w : A → ℕ) (lt : List A → List A → Prop)
    (stable : ∀ a b s t, weight w s = weight w t → lt s t → lt (a++s++b) (a++t++b))
    {s t : List A} (h : DegreeLex w lt s t) (a b : List A) :
    DegreeLex w lt (a++s++b) (a++t++b) := by
  rcases h with h|⟨e,h⟩
  · left
    simp only [weight_append]
    omega
  · exact Or.inr ⟨by simp only [weight_append,e],stable _ _ _ _ e h⟩

theorem homogeneous_order (w : A → ℕ) (lt : List A → List A → Prop)
    {s t : List A} (e : weight w s = weight w t) :
    DegreeLex w lt s t ↔ lt s t := by simp [DegreeLex,e]

end LabuteMildnessAndTameGaloisSystems

end
