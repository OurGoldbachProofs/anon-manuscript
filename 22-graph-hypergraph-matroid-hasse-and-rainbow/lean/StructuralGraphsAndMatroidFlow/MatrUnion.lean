module

public import StructuralGraphsAndMatroidFlow.MatrSparse

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {M N : Matroid α} {I : Set α}

variable [Finite α] {ι : Type*} [Fintype ι]

lemma rankSubmodular (M : Matroid α) (X Y : Set α) :
    rank M (X ∩ Y) + rank M (X ∪ Y) ≤ rank M X + rank M Y := by
  have h (S : Set α) : M.eRk S ≠ ⊤ := eRk_ne_top_iff.mpr (RankFinite.isRkFinite S)
  unfold rank
  rw [← ENat.toNat_add (h _) (h _), ← ENat.toNat_add (h _) (h _)]
  exact ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le X Y)
    (by simp [h])

lemma rankSumSubmodular (L : ι → Matroid α) :
    IntersectingSubmodular (fun S => ∑ i, rank (L i) S) := by
  intro S T _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => rankSubmodular (L i) S T

/-- Union on a specified common ground set. -/
noncomputable def unionMatroid (L : ι → Matroid α) (E : Set α) : Matroid α :=
  sparseMatroid E _ (rankSumSubmodular L)

theorem unionIndep {L : ι → Matroid α} {E A : Set α} (hg : ∀ i, E ⊆ (L i).E) :
    (unionMatroid L E).Indep A ↔ A ⊆ E ∧ Partitionable L A := by
  constructor
  · intro h
    change Sparse E (fun S => ∑ i, rank (L i) S) A at h
    refine ⟨h.1, (matroidPartition _ _ (fun i => h.1.trans (hg i))).mpr ?_⟩
    intro X hx
    simpa only [inter_eq_self_of_subset_right hx] using h.2 X (hx.trans h.1)
  rintro ⟨ha, P, hp, _, he⟩
  refine (sparseIndep.mpr ⟨ha, ?_⟩)
  intro S _
  exact coverBound hp (inter_subset_left.trans he.ge) inter_subset_right

theorem matroidUnionRank (L : ι → Matroid α) {E A : Set α}
    (hg : ∀ i, E ⊆ (L i).E) (ha : A ⊆ E) :
    ∃ B ⊆ A, rank (unionMatroid L E) A = (∑ i, rank (L i) B) + (A \ B).ncard ∧
      ∀ C ⊆ A, rank (unionMatroid L E) A ≤ (∑ i, rank (L i) C) + (A \ C).ncard := by
  obtain ⟨T, B, ht, hp, hb, he, hmax, hmin⟩ :=
    partitionMinMax L A (fun i => ha.trans (hg i))
  have hr : rank (unionMatroid L E) A = T.ncard := by
    refine le_antisymm ?_ (indep_le_rank ((unionIndep hg).mpr ⟨ht.trans ha, hp⟩) ht)
    obtain ⟨J, hj⟩ := (unionMatroid L E).exists_isBasis A ha
    rw [rank_basis hj]
    exact hmax J hj.subset ((unionIndep hg).mp hj.indep).2
  rw [hr]
  exact ⟨B, hb, he, hmin⟩

end Edmonds
end StructuralGraphsAndMatroidFlow

