import ErdosHajnalBlockadesAndSixVertexSystems.EhbACutClique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

theorem clique_free_iff_induced :
    G.CliqueFree r ↔ InducedFree (SimpleGraph.completeGraph (Fin r)) G :=
  ⟨fun hf ⟨e⟩ => e.isContained.not_cliqueFree hf,
   fun hf => Classical.byContradiction (fun h => hf ⟨SimpleGraph.topEmbeddingOfNotCliqueFree h⟩)⟩

theorem clique_free_iff_lt [Finite V] : G.CliqueFree r ↔ G.cliqueNum < r := by
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact lt_of_not_ge (fun hr => hs.not_cliqueFree (hf.mono hr))
  · intro h t ht
    exact (lt_irrefl r) (lt_of_le_of_lt (ht.card_eq ▸ ht.isClique.card_le_cliqueNum) h)

theorem neighbourhood_clique [Finite V] (G : SimpleGraph V) (x : V) :
    (G.induce (G.neighborSet x)).cliqueNum < G.cliqueNum := by
  classical
  obtain ⟨s, hs, hsub, hc⟩ := induced_max_clique G (G.neighborSet x)
  have hn : x ∉ s := fun h => G.loopless.irrefl x (hsub h)
  have hi : G.IsClique (insert x s : Finset V) := by
    rw [Finset.coe_insert]
    exact hs.insert (fun _ h _ => hsub h)
  rw [← hc, ← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Finset.card_insert_of_notMem hn]
  exact hi.card_le_cliqueNum

theorem neighbourhood_partition [Finite V] (G : SimpleGraph V) (x : V) :
    Nat.card V = Nat.card (G.neighborSet x) + Nat.card (Gᶜ.neighborSet x) + 1 := by
  have h : (G.neighborSet x)ᶜ = insert x (Gᶜ.neighborSet x) := by
    ext y
    by_cases he : x = y
    · simp [he]
    · simp [he, Ne.symm he]
  rw [← order_parts (G.neighborSet x), h, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp),
    Nat.add_assoc]

/-- Ramsey bound with exact binomial threshold, including empty graphs. -/
theorem ramsey_binomial {V : Type} [Finite V] (G : SimpleGraph V) (k l : ℕ)
    (hk : G.cliqueNum ≤ k) (hl : Gᶜ.cliqueNum ≤ l) :
    Nat.card V < (k + l).choose k := by
  rcases isEmpty_or_nonempty V with h | h
  · rw [show Nat.card V = 0 by simp]
    exact Nat.choose_pos (Nat.le_add_right _ _)
  cases k with
  | zero => exact (G.cliqueNum_ne_zero_of_finite (by omega)).elim
  | succ k =>
    cases l with
    | zero => exact (Gᶜ.cliqueNum_ne_zero_of_finite (by omega)).elim
    | succ l =>
      let x := Classical.arbitrary V
      have ha := ramsey_binomial (G.induce (G.neighborSet x)) k (l + 1)
        (Nat.le_of_lt_succ ((neighbourhood_clique G x).trans_le hk))
        (by rw [induced_compl]; exact (SimpleGraph.cliqueNum_induce_le _).trans hl)
      have hb := ramsey_binomial (G.induce (Gᶜ.neighborSet x)) (k + 1) l
        ((SimpleGraph.cliqueNum_induce_le _).trans hk)
        (by rw [induced_compl]; exact Nat.le_of_lt_succ
              ((neighbourhood_clique Gᶜ x).trans_le hl))
      rw [neighbourhood_partition G x, show k + 1 + (l + 1) = (k + (l + 1)).succ by omega,
        ← Nat.succ_eq_add_one k, Nat.choose_succ_succ]
      rw [show k + 1 + l = k + (l + 1) by omega, ← Nat.succ_eq_add_one k] at hb
      omega
termination_by k + l

end Ehb
