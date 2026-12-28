module
public import QuarticDelPezzoAndKummerBrauerManin.QdpDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module Bit V] [Module.Finite Bit V]

theorem short_support (v : I → V) {b : V} (hb : b ∈ Submodule.span Bit (Set.range v)) :
    ∃ s : Finset I, s.card ≤ Module.finrank Bit V ∧ ∑ i ∈ s, v i = b := by
  classical
  obtain ⟨J,f,hf,hs,hl⟩ := exists_linearIndependent' Bit v
  let _ := Fintype.ofInjective f hf
  rw [← hs,Submodule.mem_span_range_iff_exists_fun] at hb
  obtain ⟨c,rfl⟩ := hb
  refine ⟨(Finset.univ.filter (fun i => c i = 1)).image f, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      ((Finset.card_univ).le.trans hl.fintype_card_le_finrank))
  · rw [Finset.sum_image hf.injOn,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (c i) with h | h <;> simp [h]

theorem obstruction_or_support (v : I → V) (b : V) :
    (∃ f : Module.Dual Bit V, (∀ i, f (v i) = 0) ∧ f b ≠ 0) ∨
    (∃ s : Finset I, s.card ≤ Module.finrank Bit V ∧ ∑ i ∈ s, v i = b) := by
  by_cases h : b ∈ Submodule.span Bit (Set.range v)
  · exact Or.inr (short_support v h)
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
  exact Or.inl ⟨f,fun i => hk (Submodule.subset_span (Set.mem_range_self i)),hf⟩

end Qdp
