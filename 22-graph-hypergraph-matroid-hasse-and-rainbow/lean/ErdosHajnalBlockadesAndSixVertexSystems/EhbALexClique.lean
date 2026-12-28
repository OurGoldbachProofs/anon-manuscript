import ErdosHajnalBlockadesAndSixVertexSystems.EhbALex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}

theorem lex_first_clique [DecidableEq V] {s : Finset (V × W)}
    (h : (lexGraph G J).IsClique s) :
    G.IsClique (s.image Prod.fst) := by
  intro x hx y hy he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  exact (lex_apart (x := u) (y := v) he).mp (h hu hv (fun e => he (congrArg _ e)))

theorem lex_column_bound [Finite W] [DecidableEq V] {s : Finset (V × W)}
    (h : (lexGraph G J).IsClique s) (x : V) :
    (s.filter fun u => u.1 = x).card ≤ J.cliqueNum := by
  classical
  let t := s.filter fun u => u.1 = x
  have hi : Set.InjOn Prod.snd (t : Set (V × W)) := by
    intro u hu v hv he
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he
  have hc : J.IsClique (t.image Prod.snd) := by
    intro a ha b hb he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hus, hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvs, hvx⟩ := Finset.mem_filter.mp hv
    exact (lex_together (x := u) (y := v) (hux.trans hvx.symm)).mp
      (h hus hvs (fun e => he (congrArg _ e)))
  exact (Finset.card_image_of_injOn hi).symm.le.trans hc.card_le_cliqueNum

theorem lex_cartesian_clique {s : Finset V} {t : Finset W} (hs : G.IsClique s)
    (ht : J.IsClique t) : (lexGraph G J).IsClique (s ×ˢ t : Finset (V × W)) := by
  intro x hx y hy he
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy
  by_cases hf : x.1 = y.1
  · exact Or.inr ⟨hf, ht hx₂ hy₂ (fun h => he (Prod.ext hf h))⟩
  · exact Or.inl (hs hx₁ hy₁ hf)

theorem lex_cliqueNum [Finite V] [Finite W] (G : SimpleGraph V) (J : SimpleGraph W) :
    (lexGraph G J).cliqueNum = G.cliqueNum * J.cliqueNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (lexGraph G J).exists_isNClique_cliqueNum
    rw [← hs.card_eq, Nat.mul_comm]
    exact (Finset.card_le_mul_card_image (f := Prod.fst) s J.cliqueNum
      (fun x _ => lex_column_bound hs.isClique x)).trans
        (Nat.mul_le_mul_left _ (lex_first_clique hs.isClique).card_le_cliqueNum)
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, ht⟩ := J.exists_isNClique_cliqueNum
    rw [← hs.card_eq, ← ht.card_eq, ← Finset.card_product]
    exact (lex_cartesian_clique hs.isClique ht.isClique).card_le_cliqueNum

theorem lex_indepNum [Finite V] [Finite W] (G : SimpleGraph V) (J : SimpleGraph W) :
    (lexGraph G J).indepNum = G.indepNum * J.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, lex_compl, lex_cliqueNum,
    SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_compl]

/-- Equalize the two parameters by taking the product with the complement. -/
theorem balanced_product [Finite V] (G : SimpleGraph V) :
    homNum (lexGraph G Gᶜ) = G.cliqueNum * G.indepNum := by
  rw [homNum_eq, lex_cliqueNum, lex_indepNum, SimpleGraph.cliqueNum_compl,
    SimpleGraph.indepNum_compl, Nat.mul_comm, max_self]

end Ehb
