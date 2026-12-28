import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeKelly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

-- A slice records all present and all absent edges in an inspection set S.
def edgeSlice (S T A : EdgeFamily V) : ℤ := if A ∩ S = T then 1 else 0

theorem edgeSlice_characterization {S T A : EdgeFamily V} (ht : T ⊆ S) (ha : T ⊆ A) :
    A ∩ S = T ↔ (S \ T) ∩ A = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp h₁
    exact h₄ (h ▸ Finset.mem_inter.mpr ⟨h₂,h₃⟩ : x ∈ T)
  · intro h
    refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.subset_inter ha ht)
    by_contra hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
    have he := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨h₂,hn⟩,h₁⟩
    rw [h] at he
    exact Finset.notMem_empty _ he

theorem edgeSlice_sum {S T : EdgeFamily V} (ht : T ⊆ S) (A : EdgeFamily V) :
    edgeSlice S T A = ∑ R ∈ (S \ T).powerset, (-1 : ℤ)^R.card * edgeHit (T ∪ R) A := by
  by_cases ha : T ⊆ A
  · have hm : (S \ T).powerset.filter (fun R => R ⊆ A) = ((S \ T) ∩ A).powerset := by
      ext R
      simp [Finset.subset_inter_iff]
    simp only [edgeSlice, edgeHit, Finset.union_subset_iff, and_iff_right ha,
      edgeSlice_characterization ht ha, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hm,
      Finset.sum_powerset_neg_one_pow_card]
  · have h : A ∩ S ≠ T := fun he => ha (he ▸ Finset.inter_subset_left : T ⊆ A)
    simp [edgeSlice, edgeHit, h, Finset.union_subset_iff, ha]

variable [Fintype V]

def edgeSlices (A S T : EdgeFamily V) : ℤ :=
  ∑ p : Equiv.Perm V, edgeSlice S T (edgeMove p A)

theorem edgeSlices_invert {S T : EdgeFamily V} (ht : T ⊆ S) (A : EdgeFamily V) :
    edgeSlices A S T = ∑ R ∈ (S \ T).powerset, (-1 : ℤ)^R.card * edgeHits A (T ∪ R) := by
  simp only [edgeSlices, edgeSlice_sum ht, edgeHits, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem edgeSlices_eq {A B S : EdgeFamily V} (h : ∀ U ⊆ S, edgeHits A U = edgeHits B U)
    (T : EdgeFamily V) : edgeSlices A S T = edgeSlices B S T := by
  by_cases ht : T ⊆ S
  · rw [edgeSlices_invert ht, edgeSlices_invert ht]
    refine Finset.sum_congr rfl fun R hr => ?_
    rw [h _ (Finset.union_subset ht ((Finset.mem_powerset.mp hr).trans Finset.sdiff_subset))]
  · have hne (X : EdgeFamily V) : X ∩ S ≠ T := fun he =>
      ht (he ▸ Finset.inter_subset_right : T ⊆ S)
    simp [edgeSlices, edgeSlice, hne]

end GraphReconstructionDeckAndAlgebraicSystems
