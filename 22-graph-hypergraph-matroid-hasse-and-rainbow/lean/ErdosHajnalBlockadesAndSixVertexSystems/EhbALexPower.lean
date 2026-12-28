import ErdosHajnalBlockadesAndSixVertexSystems.EhbALexClique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type} {H : SimpleGraph U} {G : SimpleGraph V} {J : SimpleGraph W}

theorem clique_embedding_le [Finite W] (e : SimpleGraph.Embedding G J) :
    G.cliqueNum ≤ J.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  simpa only [Finset.card_map, hs.card_eq] using (clique_map e hs.isClique).card_le_cliqueNum

theorem iso_cliqueNum [Finite V] [Finite W] (e : SimpleGraph.Iso G J) :
    G.cliqueNum = J.cliqueNum :=
  le_antisymm (clique_embedding_le e.toEmbedding) (clique_embedding_le e.symm.toEmbedding)

theorem iso_indepNum [Finite V] [Finite W] (e : SimpleGraph.Iso G J) :
    G.indepNum = J.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, ← SimpleGraph.cliqueNum_compl]
  exact le_antisymm (clique_embedding_le (SimpleGraph.Embedding.complEquiv e.toEmbedding))
    (clique_embedding_le (SimpleGraph.Embedding.complEquiv e.symm.toEmbedding))

/-- Relabel a positive lexicographic power on an initial segment.
One construction simultaneously preserves avoidance of all prime patterns. -/
theorem lex_power [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    ∃ J : SimpleGraph (Fin (Fintype.card V ^ k)),
      J.cliqueNum = G.cliqueNum ^ k ∧ J.indepNum = G.indepNum ^ k ∧
      ∀ (A : Type) (F : SimpleGraph A), IsPrime F → InducedFree F G → InducedFree F J := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      let p := Fintype.equivFinOfCardEq (α := V) (n := Fintype.card V ^ 1) (by simp)
      let e := SimpleGraph.Iso.comap p.symm G
      refine ⟨_, (iso_cliqueNum e).trans (pow_one _).symm,
        (iso_indepNum e).trans (pow_one _).symm, ?_⟩
      intro A F _ hf
      exact inducedFree_restrict hf e.toEmbedding
    obtain ⟨J, hω, hα, hf⟩ := ih (by omega)
    let p := Fintype.equivFinOfCardEq (α := Fin (Fintype.card V ^ k) × V)
      (n := Fintype.card V ^ (k + 1)) (by rw [Fintype.card_prod, Fintype.card_fin, pow_succ])
    let e := SimpleGraph.Iso.comap p.symm (lexGraph J G)
    refine ⟨_, (iso_cliqueNum e).trans ?_, (iso_indepNum e).trans ?_, ?_⟩
    · rw [lex_cliqueNum, hω, pow_succ]
    · rw [lex_indepNum, hα, pow_succ]
    · intro A F hp hg
      exact inducedFree_restrict (lex_free hp (hf A F hp hg) hg) e.toEmbedding

theorem lex_power_hom [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    ∃ J : SimpleGraph (Fin (Fintype.card V ^ k)),
      homNum J = homNum G ^ k ∧
      ∀ (A : Type) (F : SimpleGraph A), IsPrime F → InducedFree F G → InducedFree F J := by
  obtain ⟨J, hω, hα, hf⟩ := lex_power G k hk
  refine ⟨J, ?_, hf⟩
  rw [homNum_eq, homNum_eq, hω, hα]
  rcases le_total G.cliqueNum G.indepNum with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h k)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h k)]

end Ehb
