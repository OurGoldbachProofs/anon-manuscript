import ErdosHajnalBlockadesAndSixVertexSystems.EhbACutClique
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASeinsche
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {s : Set V}

theorem antiCut_sum (h : AntiCut G s) :
    Nonempty (SimpleGraph.Iso ((G.induce s).sum (G.induce sᶜ)) G) := by
  classical
  refine ⟨⟨Equiv.Set.sumCompl s, ?_⟩⟩
  rintro (x|x) (y|y)
  · rfl
  · change G.Adj x.val y.val ↔ (false = true)
    simp [h.2.2 _ x.property _ y.property]
  · change G.Adj x.val y.val ↔ (false = true)
    rw [G.adj_comm]
    simp [h.2.2 _ y.property _ x.property]
  · rfl

theorem antiCut_eh [Finite V] (h : AntiCut G s) (ha : HasEH (G.induce s))
    (hb : HasEH (G.induce sᶜ)) : HasEH G := by
  obtain ⟨e⟩ := antiCut_sum h
  exact eh_mono e.symm.toEmbedding (eh_sum ha hb)

theorem subsingleton_product [Subsingleton V] (G : SimpleGraph V) : CliqueProduct G := by
  unfold CliqueProduct
  rcases isEmpty_or_nonempty V with h | h
  · simp
  · exact (Nat.card_unique (α := V)).le.trans
      (Nat.mul_pos (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
        (Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite))

/-- The host inequality and the forbidden-pattern result follow by induction
on the same decomposition. The second conclusion is about graphs avoiding
the cograph, with exponent determined by the substitution proof. -/
theorem cograph_results {V : Type} [Finite V] (G : SimpleGraph V)
    (hf : InducedFree (SimpleGraph.pathGraph 4) G) :
    CliqueProduct G ∧ HasEH G := by
  classical
  rcases subsingleton_or_nontrivial V with h | h
  · exact ⟨subsingleton_product G, eh_subsingleton G⟩
  let _ := Fintype.ofFinite V
  have hs := seinsche_split G hf (Fintype.one_lt_card_iff_nontrivial.mpr h)
  have step : ∀ J : SimpleGraph V, InducedFree (SimpleGraph.pathGraph 4) J →
      ∀ t, AntiCut J t → CliqueProduct J ∧ HasEH J := by
    intro J hj t ht
    have ha := cograph_results (J.induce t) (inducedFree_restrict hj
      (SimpleGraph.Embedding.induce t))
    have hb := cograph_results (J.induce tᶜ) (inducedFree_restrict hj
      (SimpleGraph.Embedding.induce tᶜ))
    exact ⟨antiCut_product ht ha.1 hb.1, antiCut_eh ht ha.2 hb.2⟩
  rcases hs with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact step G hf t ht
  · obtain ⟨hp, he⟩ := step Gᶜ (path4_free_compl hf) t ht
    exact ⟨(cliqueProduct_compl G).mp hp, eh_compl.mp he⟩
termination_by Nat.card V
decreasing_by
  · exact part_smaller ht.2.1
  · exact part_smaller (antiCut_swap ht).2.1

theorem cograph_product [Finite V] (hf : InducedFree (SimpleGraph.pathGraph 4) G) :
    Nat.card V ≤ G.cliqueNum * G.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl]
  exact (cograph_results G hf).1

theorem eh_cograph [Finite V] (hf : InducedFree (SimpleGraph.pathGraph 4) G) : HasEH G :=
  (cograph_results G hf).2

end Ehb
