import VizingCartesianDominationSystems.VcdReserveBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem hou_lu_split (hd : Dominates (G.boxProd H) D) {P : Finset V} (hp : Pack G P) :
    ∃ E : Finset (V × W), P.card * gamma H + E.card ≤ D.card ∧
      ∀ y, gamma G ≤ P.card + mass E (ball H y) := by
  classical
  let S := fun c => (save_block hd c).choose
  have h (c : V) : Saved G H D c (S c) := (save_block hd c).choose_spec
  let A := P.biUnion S
  have ha : A ⊆ D := by
    intro p hq
    obtain ⟨c,_,ht⟩ := Finset.mem_biUnion.mp hq
    exact (h c).1 ht
  have hc : P.card * gamma H ≤ A.card := by
    have hs : (P : Set V).PairwiseDisjoint S := by
      intro c hpc d hpd hne
      apply Finset.disjoint_left.mpr
      rintro ⟨x,y⟩ hx hy
      exact hne (pack_unique G hp hpc hpd (turn G ((h c).2.2.1 x y hx))
        (turn G ((h d).2.2.1 x y hy)))
    unfold A
    rw [Finset.card_biUnion hs, ← const_sum]
    exact Finset.sum_le_sum fun c _ => (h c).2.1
  refine ⟨D \ A,by have := Finset.card_sdiff_add_card_eq_card ha; omega,fun y => ?_⟩
  let t := fun c => ((h c).2.2.2 y).choose
  let B := project (D \ A) (ball H y)
  have hh : Dominates G (P.image t ∪ B) := by
    intro x
    obtain ⟨⟨a,b⟩,hab,hn⟩ := hd (x,y)
    by_cases hu : (a,b) ∈ A
    · obtain ⟨c,hpc,hw⟩ := Finset.mem_biUnion.mp hu
      exact ⟨t c,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpc),
        ((h c).2.2.2 y).choose_spec x a b hw hn⟩
    · have e : Near H y b ∧ Near G x a := by
        rcases (product_near G H).mp hn with ⟨he,rfl⟩|⟨he,rfl⟩
        · exact ⟨near_self H _,he⟩
        · exact ⟨he,near_self G _⟩
      exact ⟨a,Finset.mem_union_right _ ((projects _).mpr
        ⟨b,(in_ball H).mpr e.1,Finset.mem_sdiff.mpr ⟨hab,hu⟩⟩),e.2⟩
  exact (gamma_le G hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (project_size _ _)))

end VizingCartesianDominationSystems
