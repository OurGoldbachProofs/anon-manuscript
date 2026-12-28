import ErdosHajnalBlockadesAndSixVertexSystems.EhbHCriticalScale
import ErdosHajnalBlockadesAndSixVertexSystems.EhbACutClique
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCNames
import ErdosHajnalBlockadesAndSixVertexSystems.EhbGPeel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem five_cycle_id : Same (SimpleGraph.cycleGraph 5) (graph 5 236) ∧
    Same (SimpleGraph.cycleGraph 5)ᶜ (graph 5 236) := by
  have e : SimpleGraph.cycleGraph 5 = graph 5 613 := by
    ext i j
    revert i j
    decide +kernel
  rw [e, ← graph_flip]
  exact ⟨match_iso (p := 17048) (by decide +kernel),
    match_iso (p := 10440) (by decide +kernel)⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem pentagon_free_dual (hf : InducedFree (SimpleGraph.cycleGraph 5) G) :
    InducedFree (SimpleGraph.cycleGraph 5) Gᶜ := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := five_cycle_id
  exact inducedFree_enlarge (inducedFree_compl.mpr hf) (j.toEmbedding.trans i.symm.toEmbedding)

theorem hom_product_lower (G : SimpleGraph V) :
    (homNum G : ℝ) ≤ (G.cliqueNum : ℝ) * G.indepNum := by
  rw [homNum_eq, ← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rcases isEmpty_or_nonempty V with hi | hn
  · simp [← SimpleGraph.cliqueNum_compl]
  · have a := Nat.pos_of_ne_zero (SimpleGraph.cliqueNum_ne_zero_of_finite G)
    have b := Nat.pos_of_ne_zero (SimpleGraph.cliqueNum_ne_zero_of_finite Gᶜ)
    rw [SimpleGraph.cliqueNum_compl] at b
    exact max_le (Nat.le_mul_of_pos_right _ b) (Nat.le_mul_of_pos_left _ a)

theorem local_pentagon_bound {τ : ℝ} {X : Finset V}
    (ih : ∀ n < Fintype.card V, ∀ (U : Type) [Fintype U], Fintype.card U = n →
      ∀ F : SimpleGraph U, InducedFree (SimpleGraph.cycleGraph 5) F →
        (n : ℝ)^τ ≤ (F.cliqueNum : ℝ) * F.indepNum)
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G) :
    ∀ S ⊂ X, ∃ I ⊆ S, Gᶜ.IsClique I ∧
      (S.card : ℝ)^τ ≤ (G.cliqueNum : ℝ)*I.card := by
  classical
  intro S hs
  have hlt := (Finset.card_lt_card hs).trans_le (Finset.card_le_univ X)
  have hu := ih S.card hlt (S : Set V) (by simp) (G.induce (S : Set V))
    (inducedFree_restrict hf (SimpleGraph.Embedding.induce _))
  obtain ⟨I, hc, sub, sz⟩ := induced_max_clique Gᶜ (S : Set V)
  rw [← induced_compl, SimpleGraph.cliqueNum_compl] at sz
  refine ⟨I, sub, hc, ?_⟩
  rw [sz]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (SimpleGraph.cliqueNum_induce_le _)) (by positivity))

end Ehb
