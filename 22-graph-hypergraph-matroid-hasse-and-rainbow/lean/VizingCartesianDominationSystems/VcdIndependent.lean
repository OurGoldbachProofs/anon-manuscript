import VizingCartesianDominationSystems.VcdFairCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

theorem aharoni_szabo {I : Finset V} (hi : Free G I) :
    cost G I * gamma H ≤ gamma (G.boxProd H) := by
  obtain ⟨Q,hq,hc⟩ := optimal G I
  obtain ⟨f,ha⟩ := assign G I Q hc
  rw [← hq]
  exact reception G _ _ _ (independent_fair hi ha hq) H

theorem independent_target {I : Finset V} (hi : Free G I) (he : cost G I = gamma G) :
    Sharp G H := by
  unfold Sharp
  rw [← he]
  exact aharoni_szabo G H hi

theorem split_graph {I : Finset V} (hi : Free G I)
    (hcl : ∀ x ∉ I, ∀ y ∉ I, Near G x y) (hn : ∀ x ∈ I, ∃ z, z ∉ I ∧ Near G x z)
    (hne : I.Nonempty) : Sharp G H := by
  classical
  refine independent_target G H hi ?_
  refine le_antisymm (cost_mono G (Finset.subset_univ _)) ?_
  obtain ⟨D,hd,hc⟩ := optimal G I
  have ex (x : V) : ∃ z, z ∉ I ∧ (x ∉ I → z = x) ∧ Near G x z := by
    by_cases h : x ∈ I
    · obtain ⟨z,hz,he⟩ := hn x h
      exact ⟨z,hz,fun h' => (h' h).elim,he⟩
    · exact ⟨x,h,fun _ => rfl,near_self G _⟩
  let f := fun x => (ex x).choose
  have hf : Dominates G (D.image f) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨y,hy,he⟩ := hc x hx
      refine ⟨f y,Finset.mem_image_of_mem _ hy,?_⟩
      by_cases hu : y ∈ I
      · rw [hi x hx _ hu he]; exact (ex y).choose_spec.2.2
      · exact (show f y = y from (ex y).choose_spec.2.1 hu).symm ▸ he
    · obtain ⟨v,hv⟩ := hne
      obtain ⟨y,hy,_⟩ := hc v hv
      exact ⟨f y,Finset.mem_image_of_mem _ hy,hcl _ hx _ (ex y).choose_spec.1⟩
  exact (gamma_le G hf).trans (Finset.card_image_le.trans hd.le)

end VizingCartesianDominationSystems
