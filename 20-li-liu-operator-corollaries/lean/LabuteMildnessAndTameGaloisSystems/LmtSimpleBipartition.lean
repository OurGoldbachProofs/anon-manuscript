import LabuteMildnessAndTameGaloisSystems.LmtBipartiteAnick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B : Type} [Fintype A] [Fintype B]

theorem cross_ideal (K : Type) [Field K] (w : A ⊕ B → ℕ) (hw : ∀ i, 0 < w i)
    (E : Finset (A × B)) :
    StronglyFree (commutingRules K w (fun e : E => e.val.1) (fun e : E => e.val.2)) :=
  weighted_bipartite K w hw _ _ (fun _ _ h => Subtype.ext h)

theorem cross_size {J : Type} [Fintype J] {u : J → A} {v : J → B}
    (h : Separated (edges u v)) : Fintype.card J ≤ Fintype.card A * Fintype.card B := by
  simpa using Fintype.card_le_of_injective _ (distinct_pairs h)

end LabuteMildnessAndTameGaloisSystems

end
