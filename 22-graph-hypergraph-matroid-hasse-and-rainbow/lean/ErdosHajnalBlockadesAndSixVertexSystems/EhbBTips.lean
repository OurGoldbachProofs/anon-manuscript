import ErdosHajnalBlockadesAndSixVertexSystems.EhbBHalfComb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- The tips themselves form a stable set. -/
theorem halfComb_tips {G : SimpleGraph V} {S : Finset V} {L : List (V × Finset V)} {p : ℝ}
    (h : HalfComb G S p L) :
    ∃ A ⊆ S, Gᶜ.IsClique A ∧ A.card = L.length := by
  classical
  let T := L.map Prod.fst
  have hp : T.Pairwise Gᶜ.Adj := h.2.map Prod.fst (fun _ _ e => e.2.2.2.1)
  have hn : T.Nodup := List.nodup_iff_pairwise_ne.mpr (hp.imp (fun e => e.ne))
  refine ⟨T.toFinset,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (h.1 b hb).1
  · intro x hx y hy e
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
    rcases lt_or_gt_of_ne (show i ≠ j from fun eq => e (congrArg T.get eq)) with l|l
    · exact hp.rel_get_of_lt l
    · exact (hp.rel_get_of_lt l).symm
  · rw [List.toFinset_card_of_nodup hn,List.length_map]

theorem halfComb_length [Finite V] {G : SimpleGraph V} {S : Finset V}
    {L : List (V × Finset V)} {p : ℝ} (h : HalfComb G S p L) :
    L.length ≤ G.indepNum := by
  obtain ⟨A,_,hc,ca⟩ := halfComb_tips h
  rw [← ca,← SimpleGraph.cliqueNum_compl]
  exact hc.card_le_cliqueNum

end Ehb
