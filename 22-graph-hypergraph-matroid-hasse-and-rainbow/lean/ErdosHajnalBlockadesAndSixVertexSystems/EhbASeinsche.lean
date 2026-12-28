import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPuncture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V}

/-- If a cut of the puncture places the crossing edge in its first side,
the other side supplies the fourth vertex of an induced path. -/
theorem puncture_gives_path (h : ¬ Split G) (v : V) {s : Set (puncture v)}
    (ha : AntiCut (G.induce (puncture v)) s) {x y : puncture v}
    (hx : x ∈ s) (hxv : ¬ G.Adj x.val v) (hyv : G.Adj y.val v)
    (hxy : G.Adj x.val y.val) :
    Nonempty (SimpleGraph.Embedding (SimpleGraph.pathGraph 4) G) := by
  have hy : y ∈ s := Classical.byContradiction (fun hn => ha.2.2 x hx y hn hxy)
  obtain ⟨z, hz, hzv⟩ := sees_side h v (antiCut_swap ha)
  exact path4_of_chain hxy hyv hzv.symm hxv (ha.2.2 y hy z hz) (ha.2.2 x hx z hz)
    (fun he => hz (Subtype.ext he ▸ hx))

theorem path4_lift_cut [Nontrivial V] (hf : InducedFree (SimpleGraph.pathGraph 4) G)
    (v : V) {s : Set (puncture v)} (ha : AntiCut (G.induce (puncture v)) s) :
    Split G := by
  by_contra hn
  obtain ⟨x, y, hxv, hyv, hxy⟩ := crossing_neighbourhood hn v
  by_cases hx : x ∈ s
  · exact hf (puncture_gives_path hn v ha hx hxv hyv hxy)
  · exact hf (puncture_gives_path hn v (antiCut_swap ha) (x := x) hx hxv hyv hxy)

/-- Seinsche decomposition: every nontrivial finite induced-P₄-free graph
admits an anticomplete cut or a complete cut. -/
theorem seinsche_split {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : InducedFree (SimpleGraph.pathGraph 4) G) (hn : 1 < Fintype.card V) :
    Split G := by
  classical
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hn
  by_cases hn' : Fintype.card V ≤ 2
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have hall : ∀ z : V, z ≠ x → z = y := by
      intro z hzx
      by_contra hzy
      have hcard : ({x,y,z} : Finset V).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
        Finset.card_pair (Ne.symm hzy)] at hcard
      omega
    have cut : ∀ J : SimpleGraph V, ¬ J.Adj x y → AntiCut J {x} := by
      intro J h
      refine ⟨Set.singleton_nonempty x, ⟨y, hxy.symm⟩, ?_⟩
      intro u hu w hw
      rw [Set.mem_singleton_iff.mp hu, hall w hw]
      exact h
    by_cases he : G.Adj x y
    · exact Or.inr ⟨_, cut Gᶜ (fun e => ((G.compl_adj _ _).mp e).2 he)⟩
    · exact Or.inl ⟨_, cut G he⟩
  let v := Classical.arbitrary V
  have hc : Fintype.card (puncture v) = Fintype.card V - 1 := by
    change Fintype.card {u : V // ¬u = v} = _
    rw [Fintype.card_subtype_compl]
    simp
  have hi := seinsche_split (G.induce (puncture v))
    (inducedFree_restrict hf (SimpleGraph.Embedding.induce (puncture v))) (by omega)
  rcases hi with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact path4_lift_cut hf v hs
  · rw [puncture_compl] at hs
    exact split_compl.mp (path4_lift_cut (path4_free_compl hf) v hs)
termination_by Fintype.card V
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := v) (fun hv => hv rfl)

end Ehb
