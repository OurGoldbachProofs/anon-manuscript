import VizingCartesianDominationSystems.VcdHallCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

theorem from_matching (P U S : Finset V) (n : ℕ)
    (hu : ∀ y ∈ S, y ∈ P ∨ y ∈ U) (f : P → U ⊕ Fin n)
    (hf : Function.Injective f) (he : ∀ x, Link G P U n x (f x)) :
    cost G S ≤ U.card + n := by
  classical
  by_cases hn : Nonempty V
  · let _ := hn
    have ex (v : U ⊕ Fin n) :
        ∃ a, (∀ x, f x = v → Near G x.val a) ∧ (∀ y : U, Sum.inl y = v → Near G y.val a) := by
      by_cases hx : ∃ x, f x = v
      · obtain ⟨x,hx⟩ := hx
        have ht := he x
        rw [hx] at ht
        rcases v with y|i
        · obtain ⟨a,h1,h2⟩ := ht
          exact ⟨a,fun z hz => (hf (hz.trans hx.symm)).symm ▸ h1,
            fun w hw => (Sum.inl.inj hw).symm ▸ h2⟩
        · exact ⟨x.val,fun z hz => Or.inl (congrArg Subtype.val (hf (hz.trans hx.symm))),
            fun _ hw => by contradiction⟩
      · rcases v with y|i
        · exact ⟨y.val,fun x h => (hx ⟨_,h⟩).elim,
            fun _ h => Or.inl (congrArg Subtype.val (Sum.inl.inj h))⟩
        · exact ⟨Classical.arbitrary V,fun x h => (hx ⟨_,h⟩).elim,fun _ h => by contradiction⟩
    let t := fun v => (ex v).choose
    have hc : Covers G S (Finset.univ.image t) := by
      intro y hy
      rcases hu _ hy with h|h
      · let x : P := ⟨y,h⟩
        exact ⟨_,Finset.mem_image_of_mem t (Finset.mem_univ (f x)),(ex (f x)).choose_spec.1 x rfl⟩
      · let x : U := ⟨y,h⟩
        exact ⟨_,Finset.mem_image_of_mem t (Finset.mem_univ (Sum.inl x)),
          (ex (Sum.inl x)).choose_spec.2 x rfl⟩
    exact (cost_le G hc).trans (Finset.card_image_le.trans (by simp))
  · exact (cost_card G S).trans (by
      rw [show S = ∅ by ext x; exact (hn ⟨x⟩).elim,Finset.card_empty]; omega)

variable [Fintype V]

theorem limited_cover {S P : Finset V} (h : Limited G 2 S) (hp : Pack G P) (hs : P ⊆ S) :
    cost G S + P.card ≤ twoMass G := by
  classical
  let U := S \ P
  have hu (y : V) (hy : y ∈ S) : y ∈ P ∨ y ∈ U :=
    or_iff_not_imp_left.mpr fun hn => Finset.mem_sdiff.mpr ⟨hy,hn⟩
  have hr : S.card ≤ twoMass G := by
    have hh : TwoLoad G (fun y => bit (y ∈ S)) := by
      intro x
      rw [bit_ball]
      exact h x
    simpa only [bit_total] using two_max G hh
  let n := twoMass G - S.card
  have hy : ∀ T ⊆ P, T.card ≤ (reachSet G U T).card + n := by
    intro T ht
    have := surplus_two G U T h hp ht hu
    unfold n
    omega
  obtain ⟨f,hf,he⟩ := hall_cover G P U n hy
  have hi := from_matching G P U S n hu f hf he
  have hsum : U.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hs
  unfold n at hi
  omega

end VizingCartesianDominationSystems
