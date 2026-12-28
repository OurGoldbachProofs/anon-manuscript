import VizingCartesianDominationSystems.VcdTreeStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}

omit [Fintype V] in
theorem peel_pack (h : Peelable G) (S : Finset V) :
    ∃ P ⊆ S, Pack G P ∧ cost G S ≤ P.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨v,hv,a,ha,ht⟩ := h S hn
      let T := select S fun x => ¬ Near G x a
      have hn' : v ∉ T := fun hh => (selected.mp hh).2 ha
      have sub : T ⊂ S := ⟨sub_select _ _,fun e => hn' (e hv)⟩
      obtain ⟨P,hp,hk,he⟩ := ih T sub
      have hne : v ∉ P := fun hy => hn' (hp hy)
      refine ⟨insert v P,Finset.insert_subset hv (Finset.Subset.trans hp sub.1),?_,?_⟩
      · intro y
        have hi (x : V) (hx : x ∈ P) (hy : Near G y v) (he' : Near G y x) : False :=
          (selected.mp (hp hx)).2 (ht _ (sub.1 (hp hx)) y (turn G hy) (turn G he'))
        refine Finset.card_le_one.mpr fun x hx z hz => ?_
        obtain ⟨hx,hxy⟩ := selected.mp hx
        obtain ⟨hz,hzy⟩ := selected.mp hz
        rcases Finset.mem_insert.mp hx with ex|ix <;> rcases Finset.mem_insert.mp hz with ez|iz
        · exact ex.trans ez.symm
        · exact (hi _ iz (ex ▸ hxy) hzy).elim
        · exact (hi _ ix (ez ▸ hzy) hxy).elim
        · exact pack_unique G hk ix iz hxy hzy
      · have hc : cost G S ≤ ({a} : Finset V).card + cost G T := by
          refine supplement G fun x hx => ?_
          by_cases he' : Near G x a
          · exact Or.inl ⟨a,Finset.mem_singleton_self _,he'⟩
          · exact Or.inr (selected.mpr ⟨hx,he'⟩)
        rw [Finset.card_singleton] at hc
        rw [Finset.card_insert_of_notMem hne]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,Finset.Subset.refl _,fun x => by simp [traceNear,select],cost_card _ _⟩

theorem trees (h : G.IsTree) (H : SimpleGraph W) : Sharp G H := by
  obtain ⟨P,_,hp,hc⟩ := peel_pack (tree_peel h) Finset.univ
  exact sharp_pack (le_antisymm (rho_le G) (hc.trans (pack_le G hp))) H

theorem paths (n : ℕ) (H : SimpleGraph W) : Sharp (SimpleGraph.pathGraph n) H := by
  cases n with
  | zero => exact sharp_pack (le_antisymm (rho_le _) ((cost_card _ Finset.univ).trans
      (by simp))) H
  | succ n => exact trees (SimpleGraph.isTree_pathGraph_add_one n) H

end VizingCartesianDominationSystems
