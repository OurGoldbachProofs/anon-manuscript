import ErdosHajnalBlockadesAndSixVertexSystems.EhbAVC
import ErdosHajnalBlockadesAndSixVertexSystems.EhbACycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}

theorem split_edge_hits {C : Set V} (h : Gᶜ.IsClique Cᶜ) {x y : V} (he : G.Adj x y) :
    x ∈ C ∨ y ∈ C :=
  or_iff_not_imp_left.mpr (fun hx => Classical.byContradiction
    (fun hy => (h hx hy he.ne).2 he))

/-- Two disjoint mutually anticomplete edges obstruct a split partition. -/
theorem matching_not_split {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : Gᶜ.Adj a c) (had : Gᶜ.Adj a d) (hbc : Gᶜ.Adj b c) (hbd : Gᶜ.Adj b d) :
    ¬ IsSplitGraph G := by
  rintro ⟨C, hc, hi⟩
  rcases split_edge_hits hi hab with h₁ | h₁ <;> rcases split_edge_hits hi hcd with h₂ | h₂
  · exact hac.2 (hc h₁ h₂ hac.1)
  · exact had.2 (hc h₁ h₂ had.1)
  · exact hbc.2 (hc h₁ h₂ hbc.1)
  · exact hbd.2 (hc h₁ h₂ hbd.1)

theorem cycle6_not_split : ¬ IsSplitGraph (SimpleGraph.cycleGraph 6) := by
  apply matching_not_split (a := 0) (b := 1) (c := 3) (d := 4)
  all_goals decide

theorem split_avoids_both (h : ¬ IsSplitGraph H) (hg : IsSplitGraph G) :
    InducedFree H G ∧ InducedFree Hᶜ G := by
  refine ⟨fun ⟨e⟩ => h (isSplit_pull e hg), ?_⟩
  rintro ⟨e⟩
  have ht := isSplit_compl (isSplit_pull e hg)
  rw [compl_compl] at ht
  exact h ht

def splitTrace (d : ℕ) : SimpleGraph (traceVertices d) := incidenceHost ⊤ ⊥

theorem splitTrace_unbounded (h : ¬ IsSplitGraph H) (d : ℕ) :
    InducedFree H (splitTrace d) ∧ InducedFree Hᶜ (splitTrace d) ∧
      d ≤ (traces (splitTrace d)).vcDim := by
  obtain ⟨h₁, h₂⟩ := split_avoids_both h (incidence_split (Fin d))
  refine ⟨h₁, h₂, ?_⟩
  simpa only [Fintype.card_fin, splitTrace] using incidence_vc (⊤ : SimpleGraph (Fin d)) ⊥

/-- Unbounded even after imposing both forbidden induced subgraphs. -/
theorem cycle6_prism_unbounded (d : ℕ) :
    InducedFree (SimpleGraph.cycleGraph 6) (splitTrace d) ∧
      InducedFree (SimpleGraph.cycleGraph 6)ᶜ (splitTrace d) ∧
      d ≤ (traces (splitTrace d)).vcDim :=
  splitTrace_unbounded cycle6_not_split d

theorem cycle5_avoids_six (H : SimpleGraph (Fin 6)) :
    InducedFree H (SimpleGraph.cycleGraph 5) := by
  rintro ⟨e⟩
  have hn := Fintype.card_le_of_injective _ e.injective
  simp only [Fintype.card_fin] at hn
  omega

theorem six_product_fails (H : SimpleGraph (Fin 6)) :
    ∃ G : SimpleGraph (Fin 5),
      InducedFree H G ∧ InducedFree Hᶜ G ∧ ¬ CliqueProduct G :=
  ⟨_, cycle5_avoids_six _, cycle5_avoids_six _, cycle5_not_cograph_product⟩

end Ehb
