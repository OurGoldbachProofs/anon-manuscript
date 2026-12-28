import ErdosHajnalBlockadesAndSixVertexSystems.EhbACutClique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U}

/-- A partition into two independent sets, either allowed to be empty. -/
def TwoIndependent (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, Gᶜ.IsClique C ∧ Gᶜ.IsClique Cᶜ

/-- A partition into a clique and an independent set. -/
def IsSplitGraph (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, G.IsClique C ∧ Gᶜ.IsClique Cᶜ

theorem pull_clique (e : SimpleGraph.Embedding H G) {C : Set V} (hc : G.IsClique C) :
    H.IsClique (e ⁻¹' C) :=
  fun _ hx _ hy hxy => e.map_rel_iff.mp (hc hx hy (e.injective.ne hxy))

theorem twoIndependent_pull (e : SimpleGraph.Embedding H G) (h : TwoIndependent G) :
    TwoIndependent H := by
  obtain ⟨C, ha, hb⟩ := h
  let f := SimpleGraph.Embedding.complEquiv e
  exact ⟨e ⁻¹' C, pull_clique f ha, pull_clique f hb⟩

theorem isSplit_pull (e : SimpleGraph.Embedding H G) (h : IsSplitGraph G) :
    IsSplitGraph H := by
  obtain ⟨C, ha, hb⟩ := h
  exact ⟨e ⁻¹' C, pull_clique e ha, pull_clique (SimpleGraph.Embedding.complEquiv e) hb⟩

theorem isSplit_compl (h : IsSplitGraph G) : IsSplitGraph Gᶜ := by
  obtain ⟨C, ha, hb⟩ := h
  exact ⟨Cᶜ, hb, by rwa [compl_compl, compl_compl]⟩

theorem twoIndependent_num (h : TwoIndependent G) : G.cliqueNum ≤ 2 := by
  classical
  obtain ⟨C, ha, hb⟩ := h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let f : s → Bool := fun x => decide (x.val ∈ C)
  have hi : Function.Injective f := by
    intro x y he
    by_contra hn
    have hn' : x.val ≠ y.val := fun e => hn (Subtype.ext e)
    have he' : x.val ∈ C ↔ y.val ∈ C := by simpa [f] using he
    have hed := hs.isClique x.property y.property hn'
    by_cases hx : x.val ∈ C
    · exact (ha hx (he'.mp hx) hn').2 hed
    · exact (hb hx (mt he'.mpr hx) hn').2 hed
  simpa only [Fintype.card_coe, hs.card_eq, Fintype.card_bool] using
    Fintype.card_le_of_injective _ hi

theorem clique_card_of_set [Finite V] {C : Set V} (hc : G.IsClique C) :
    Nat.card C ≤ G.cliqueNum := by
  classical
  let _ := Fintype.ofFinite V
  have h : G.IsClique (C.toFinset : Set V) := by simpa only [Set.coe_toFinset] using hc
  simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using h.card_le_cliqueNum

theorem twoIndependent_order [Finite V] (h : TwoIndependent G) :
    Nat.card V ≤ 2 * Gᶜ.cliqueNum := by
  obtain ⟨C, ha, hb⟩ := h
  rw [two_mul, ← order_parts C]
  exact Nat.add_le_add (clique_card_of_set ha) (clique_card_of_set hb)

theorem twoIndependent_incompatible [Finite V] (hn : 5 ≤ Nat.card V) :
    ¬ (TwoIndependent G ∧ TwoIndependent Gᶜ) := by
  rintro ⟨ha, hb⟩
  have ht := twoIndependent_order ha
  have hc := twoIndependent_num hb
  omega

end Ehb
