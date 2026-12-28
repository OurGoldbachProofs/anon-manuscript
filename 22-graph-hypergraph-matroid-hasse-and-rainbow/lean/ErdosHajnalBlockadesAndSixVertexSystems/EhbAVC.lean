import ErdosHajnalBlockadesAndSixVertexSystems.EhbATwoParts
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAShattering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type} [Fintype U]

theorem incidence_left_independent (R : SimpleGraph (Finset U)) :
    (incidenceHost (⊥ : SimpleGraph U) R)ᶜ.IsClique (points U) := by
  intro x hx y hy he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hy
  exact ⟨he, fun h => h⟩

theorem incidence_left_clique (R : SimpleGraph (Finset U)) :
    (incidenceHost (⊤ : SimpleGraph U) R).IsClique (points U) := by
  intro x hx y hy he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hy
  exact fun h => he (congrArg Sum.inl h)

theorem incidence_right_independent (L : SimpleGraph U) :
    (incidenceHost L ⊥)ᶜ.IsClique (points U : Set (U ⊕ Finset U))ᶜ := by
  rintro (x|x) hx (y|y) hy he
  · exact (hx (points_left x)).elim
  · exact (hx (points_left x)).elim
  · exact (hy (points_left y)).elim
  · exact ⟨he, fun h => h⟩

theorem incidence_right_clique (L : SimpleGraph U) :
    (incidenceHost L ⊤).IsClique (points U : Set (U ⊕ Finset U))ᶜ := by
  rintro (x|x) hx (y|y) hy he
  · exact (hx (points_left x)).elim
  · exact (hx (points_left x)).elim
  · exact (hy (points_left y)).elim
  · exact fun h => he (congrArg Sum.inr h)

theorem incidence_bipartite (U : Type) [Fintype U] :
    TwoIndependent (incidenceHost (⊥ : SimpleGraph U) ⊥) :=
  ⟨points U, incidence_left_independent _, incidence_right_independent _⟩

theorem incidence_cobipartite (U : Type) [Fintype U] :
    TwoIndependent (incidenceHost (⊤ : SimpleGraph U) ⊤)ᶜ := by
  rw [TwoIndependent, compl_compl]
  exact ⟨points U, incidence_left_clique _, incidence_right_clique _⟩

theorem incidence_split (U : Type) [Fintype U] :
    IsSplitGraph (incidenceHost (⊤ : SimpleGraph U) ⊥) :=
  ⟨points U, incidence_left_clique _, incidence_right_independent _⟩

abbrev traceVertices (d : ℕ) := Fin d ⊕ Finset (Fin d)

theorem trace_order (d : ℕ) : Fintype.card (traceVertices d) = d + 2 ^ d := by
  simp [traceVertices, Fintype.card_finset]

/-- No single forbidden pattern of order at least five can bound the
neighbourhood VC-dimension. One of two explicit incidence constructions
works for every dimension. -/
theorem unbounded_vc [Finite V] (H : SimpleGraph V) (hn : 5 ≤ Nat.card V) (d : ℕ) :
    ∃ G : SimpleGraph (traceVertices d), InducedFree H G ∧ d ≤ (traces G).vcDim := by
  by_cases hb : TwoIndependent H
  · refine ⟨incidenceHost ⊤ ⊤, ?_, ?_⟩
    · rintro ⟨e⟩
      exact twoIndependent_incompatible hn ⟨hb,
        twoIndependent_pull (SimpleGraph.Embedding.complEquiv e) (incidence_cobipartite _)⟩
    · simpa only [Fintype.card_fin] using incidence_vc (⊤ : SimpleGraph (Fin d)) ⊤
  · refine ⟨incidenceHost ⊥ ⊥, ?_, ?_⟩
    · rintro ⟨e⟩
      exact hb (twoIndependent_pull e (incidence_bipartite _))
    · simpa only [Fintype.card_fin] using incidence_vc (⊥ : SimpleGraph (Fin d)) ⊥

end Ehb
