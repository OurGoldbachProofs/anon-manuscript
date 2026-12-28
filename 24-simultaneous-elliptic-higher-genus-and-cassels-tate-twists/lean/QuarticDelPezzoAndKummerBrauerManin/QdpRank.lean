module
public import QuarticDelPezzoAndKummerBrauerManin.QdpChecks
public import QuarticDelPezzoAndKummerBrauerManin.QdpCohomology

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

theorem missing_spike (f : Test) (h : f 1 = 0) : ∃ i, f (spike i) = 0 := by
  by_contra! hn
  have one : ∀ i, f (spike i) = 1 := fun i =>
    (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ (hn i)
  rw [← spikes_sum, map_sum] at h
  simp only [one, Fin.sum_univ_five] at h
  exact (by decide : (1:Bit)+1+1+1+1 ≠ 0) h

theorem three_cuts (C : Submodule Bit Word) (t : Slot) (ht : ∀ a ∈ C, a t = 0)
    (hc : ∀ i, ∃ f : Test, C ≤ f.ker ∧ f 1 = 0 ∧ f (spike i) = 1) :
    Module.finrank Bit C ≤ 2 := by
  obtain ⟨f,hf,h1,hi⟩ := hc t
  obtain ⟨j,hj⟩ := missing_spike f h1
  obtain ⟨g,hg,h2,hk⟩ := hc j
  have a : f.ker < ⊤ := lt_top_iff_ne_top.mpr (fun h => by
    have m : spike t ∈ f.ker := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (hi.symm.trans (LinearMap.mem_ker.mp m)))
  have b : f.ker ⊓ g.ker < f.ker := by
    refine lt_of_le_not_ge inf_le_left (fun h => ?_)
    have m : spike j ∈ f.ker ⊓ g.ker := h (LinearMap.mem_ker.mpr hj)
    exact one_ne_zero (hk.symm.trans (LinearMap.mem_ker.mp m.2))
  have c : C < f.ker ⊓ g.ker := by
    refine lt_of_le_not_ge (le_inf hf hg) (fun h => ?_)
    exact one_ne_zero (ht 1 (h ⟨h1,h2⟩))
  have r := Submodule.finrank_lt_finrank_of_lt a
  have s := Submodule.finrank_lt_finrank_of_lt b
  have u := Submodule.finrank_lt_finrank_of_lt c
  have r' : Module.finrank Bit f.ker < 5 := by simpa [Word, Slot] using r
  omega

variable {G : Type} [Group G] (A : Action G)

theorem rank_bound (t : Slot) (ht : Pivot A t) : Module.finrank Bit (code A t) ≤ 2 :=
  three_cuts _ t (fun a ha => (show Admissible A t a from ha).pivot)
    (fun i => check_at A t i ht)

theorem hOne_classification [Fintype G] :
    ∃ d : ℕ, d ≤ 2 ∧ Nonempty (HOne A ≃+ (Fin d → Bit)) := by
  obtain ⟨t,ht⟩ := pivot_exists A
  exact ⟨_, rank_bound A t ht, ⟨(hOneEquiv A t ht).symm.trans
    (Module.finBasis Bit (code A t)).equivFun.toAddEquiv⟩⟩

end Qdp
