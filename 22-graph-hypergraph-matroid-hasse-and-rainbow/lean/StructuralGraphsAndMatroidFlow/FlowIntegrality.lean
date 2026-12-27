module

public import StructuralGraphsAndMatroidFlow.FlowResidual

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Finset
namespace Network
variable {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K] [LinearOrder K]
  [IsStrictOrderedRing K] {c : V → V → K} {s t : V}

/-- Net flow induced by a directed shipping plan. -/
def balance (g : V → V → K) (i j : V) := g i j - g j i

def Directed (c : V → V → K) (s t : V) (g : V → V → K) : Prop :=
  (∀ i j, 0 ≤ g i j ∧ g i j ≤ c i j) ∧
  ∀ i, i ≠ s → i ≠ t → ∑ j, g i j = ∑ j, g j i

omit [DecidableEq V] in
lemma Directed.feasible {g : V → V → K} (h : Directed c s t g) :
    Feasible c s t (balance g) := by
  refine ⟨fun i j => by simp [balance], fun i j =>
    (sub_le_self _ (h.1 j i).1).trans (h.1 i j).2, ?_⟩
  intro i hi hi'
  rw [net]
  simp only [balance, sum_sub_distrib,h.2 i hi hi', sub_self]

theorem fordFulkerson (hc : ∀ i j, 0 ≤ c i j) (ho : Optimum c s t) :
    ∃ g S, Directed c s t g ∧ s ∈ S ∧ t ∉ S ∧ net (balance g) s = capacity c S := by
  obtain ⟨f,S,hf,a,b,e⟩ := ho
  let g := fun i j => max (f i j) 0
  have h : balance g = f := by
    funext i j
    unfold balance g
    rw [hf.1 i j]
    rcases le_total (f j i) 0 with l | l
    · rw [max_eq_left (neg_nonneg.mpr l), max_eq_right l, sub_zero]
    · rw [max_eq_right (neg_nonpos.mpr l), max_eq_left l, zero_sub]
  refine ⟨g,S,⟨fun i j => ⟨le_max_right ..,max_le (hf.2.1 _ _) (hc _ _)⟩,?_⟩,a,b,by rw [h,e]⟩
  intro i hi hi'
  have u := hf.2.2 i hi hi'
  rw [← h, net] at u
  simp only [balance,sum_sub_distrib,sub_eq_zero] at u
  exact u

theorem integrality {c : V → V → ℤ} (hc : ∀ i j, 0 ≤ c i j) (hst : s ≠ t) :
    ∃ g : V → V → ℤ, Directed c s t g ∧
      Directed (fun i j => (c i j : ℝ)) s t (fun i j => (g i j : ℝ)) ∧
      (∀ f, Directed (fun i j => (c i j : ℝ)) s t f →
        net (balance f) s ≤ ((net (balance g) s : ℤ) : ℝ)) ∧
      ∃ S, s ∈ S ∧ t ∉ S ∧ net (balance g) s = capacity c S := by
  obtain ⟨g,S,hg,a,b,e⟩ := fordFulkerson hc (integralFlow hc hst)
  refine ⟨g,hg,⟨?_,?_⟩,?_,S,a,b,e⟩
  · intro i j
    dsimp only
    exact_mod_cast hg.1 i j
  · intro i hi hi'
    dsimp only
    exact_mod_cast hg.2 i hi hi'
  · intro f hf
    rw [e]
    simpa only [capacity, Int.cast_sum] using weakDuality hf.feasible a b

end Network

end StructuralGraphsAndMatroidFlow
