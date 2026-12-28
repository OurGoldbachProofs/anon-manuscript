module
public import QuarticDelPezzoAndKummerBrauerManin.QdpWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

def spike (i : Slot) : Word := Pi.single i 1

theorem spike_apply (i j : Slot) : spike i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

theorem spikes_sum : ∑ i, spike i = 1 := by
  funext j
  simp [Finset.sum_apply, spike_apply]

abbrev Test := Word →ₗ[Bit] Bit

def readAt (i : Slot) : Test := LinearMap.proj i

theorem pair_check (C : Submodule Bit Word) (i j : Slot) (hij : j ≠ i)
    (h : ∀ a ∈ C, a i = a j) :
    ∃ f : Test, C ≤ f.ker ∧ f 1 = 0 ∧ f (spike i) = 1 := by
  refine ⟨readAt i - readAt j, ?_, sub_self _, ?_⟩
  · intro a ha
    exact sub_eq_zero.mpr (h a ha)
  · change spike i i - spike i j = 1
    simp [spike_apply, hij]

variable {G : Type} [Group G] (A : Action G)

theorem norm_spike (g : G) (i : Slot) : normRow A g (spike i) = (flip A g i : Bit) := by
  simp [normRow, spike_apply]

theorem check_at (t i : Slot) (ht : Pivot A t) :
    ∃ f : Test, code A t ≤ f.ker ∧ f 1 = 0 ∧ f (spike i) = 1 := by
  by_cases hi : A.Active i
  · obtain ⟨g,_,hs⟩ := hi
    refine ⟨normRow A g, fun a ha => (show Admissible A t a from ha).rows g, row_one A g, ?_⟩
    rw [norm_spike, flip, hs]
    norm_num
  · by_cases h : i = t
    · subst i
      obtain ⟨j,hj⟩ := exists_ne t
      apply pair_check _ _ _ hj
      intro a ha
      have q : Admissible A t a := ha
      rw [q.pivot, q.off j (fun h => hi (ht j h))]
    · apply pair_check _ _ _ (Ne.symm h)
      intro a ha
      have q : Admissible A t a := ha
      rw [q.pivot, q.off i hi]

end Qdp
