import ErdosHajnalBlockadesAndSixVertexSystems.EhbBVCOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Incomparable neighborhoods on a nonedge have no common neighbor. -/
theorem vc_one_nested (hd : (traces G).vcDim ≤ 1) {x y z : V}
    (hx : G.Adj x z) (hy : G.Adj y z) (hn : ¬ G.Adj x y) (S : Finset V) :
    rowIn G x S ⊆ rowIn G y S ∨ rowIn G y S ⊆ rowIn G x S := by
  by_cases he : x = y
  · exact Or.inl (by rw [he])
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp h.1
  obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp h.2
  obtain ⟨sb,eb⟩ := rowIn_spec.mp hb
  obtain ⟨sc,ec⟩ := rowIn_spec.mp hc
  have bn : ¬ G.Adj b y := fun e => hb' (rowIn_spec.mpr ⟨sb,e.symm⟩)
  have cn : ¬ G.Adj c x := fun e => hc' (rowIn_spec.mpr ⟨sc,e.symm⟩)
  have h' := vc_four_rows he hx.symm hy.symm eb.symm bn cn ec.symm (G.loopless.irrefl _) hn
  omega

/-- In the triangle-free case a maximum-degree vertex and its first two layers
cut off a bipartite component. Isolated vertices count as one-vertex components. -/
theorem vc_one_layers (hd : (traces G).vcDim ≤ 1)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    {S : Finset V} (hs : S.Nonempty) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.Nonempty ∧ Gᶜ.IsClique A ∧ Gᶜ.IsClique B ∧
      FullCross Gᶜ (A ∪ B) (S \ (A ∪ B)) := by
  classical
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image S (fun x => (rowIn G x S).card) hs
  let B := rowIn G v S
  let A := S.filter (fun x => x = v ∨ ∃ b ∈ B, G.Adj x b)
  have ha : A ⊆ S := Finset.filter_subset _ _
  have hb : B ⊆ S := fun _ e => (rowIn_spec.mp e).1
  have fac : ∀ x ∈ A, rowIn G x S ⊆ B ∧ x ∉ B := by
    intro x hx
    obtain ⟨hxs,e⟩ := Finset.mem_filter.mp hx
    rcases e with rfl | ⟨b,hb',e⟩
    · exact ⟨Finset.Subset.refl _,fun h => (rowIn_spec.mp h).2.ne rfl⟩
    have e' := (rowIn_spec.mp hb').2
    have hn := ht v b x e' e.symm
    refine ⟨?_,fun h => hn (rowIn_spec.mp h).2.symm⟩
    rcases vc_one_nested hd e e' hn S with l|l
    · exact l
    · exact (Finset.eq_of_subset_of_card_le l (hmax x hxs)).ge
  refine ⟨A,ha,B,hb,⟨v,Finset.mem_filter.mpr ⟨hv,Or.inl rfl⟩⟩,?_,?_,?_⟩
  · intro x hx y hy ne
    exact (SimpleGraph.compl_adj _ _ _).mpr
      ⟨ne,fun e => (fac y hy).2 ((fac x hx).1 (rowIn_spec.mpr ⟨ha hy,e⟩))⟩
  · intro x hx y hy ne
    have e := (rowIn_spec.mp (show x ∈ B from hx)).2
    have e' := (rowIn_spec.mp (show y ∈ B from hy)).2
    exact (SimpleGraph.compl_adj _ _ _).mpr ⟨ne,ht y v x e'.symm e⟩
  · intro x hx y hy
    obtain ⟨hys,hn⟩ := Finset.mem_sdiff.mp hy
    refine (SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => hn (e ▸ hx),?_⟩
    intro e
    apply hn
    rcases Finset.mem_union.mp hx with a|b
    · exact Finset.mem_union_right _ ((fac x a).1 (rowIn_spec.mpr ⟨hys,e⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hys,Or.inr ⟨x,b,e.symm⟩⟩)

end Ehb
