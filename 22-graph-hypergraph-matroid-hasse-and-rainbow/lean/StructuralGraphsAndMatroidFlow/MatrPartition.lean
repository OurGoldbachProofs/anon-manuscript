module

public import StructuralGraphsAndMatroidFlow.MatrIntersection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {M N : Matroid α} {I : Set α}

variable {ι : Type*}

/-- Disjoint independent parts, including empty classes. -/
def Partitionable (M : ι → Matroid α) (A : Set α) : Prop :=
  ∃ P : ι → Set α, (∀ i, (M i).Indep (P i)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i, P i) = A

lemma project {L : ι → Matroid α} {S : Set (ι × α)}
    (h : (Matroid.sum' L).Indep S) (hi : InjOn Prod.snd S) :
    Partitionable L (Prod.snd '' S) := by
  refine ⟨fun i => Prod.mk i ⁻¹' S, sum'_indep_iff.mp h, ?_, ?_⟩
  · intro i j hne
    rw [disjoint_left]
    intro x hx hy
    exact hne (congrArg Prod.fst (hi (x₁ := (i, x)) hx (x₂ := (j, x)) hy rfl))
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi'⟩
      exact ⟨(i,x), hi', rfl⟩
    · rintro ⟨⟨i,u⟩, hu, rfl⟩
      exact ⟨i, hu⟩

variable [Finite α] [Fintype ι]

lemma slicing (S : Set (ι × α)) : S.ncard = ∑ i, (Prod.mk i ⁻¹' S).ncard := by
  let f := fun i : ι => Prod.mk i '' (Prod.mk i ⁻¹' S)
  have ht : S = ⋃ i, f i := by
    ext ⟨i, u⟩
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨i, u, h, rfl⟩
    · rintro ⟨j, v, hv, heq⟩
      exact heq ▸ (show (j,v) ∈ S from hv)
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    change Disjoint (f i) (f j)
    rw [disjoint_left]
    rintro a ⟨u, _, hu⟩ ⟨v, _, hv⟩
    exact hij (congrArg Prod.fst (hu.trans hv.symm))
  calc
    S.ncard = (⋃ i, f i).ncard := congrArg ncard ht
    _ = ∑ i, (f i).ncard := by
      rw [ncard_iUnion_of_finite (fun i => Set.toFinite (f i)) hd, finsum_eq_sum_of_fintype]
    _ = _ := Finset.sum_congr rfl fun i _ =>
      ncard_image_of_injective _ (Prod.mk_right_injective i)

lemma rankCopies (L : ι → Matroid α) (B : Set α) (hb : ∀ i, B ⊆ (L i).E) :
    rank (Matroid.sum' L) (univ ×ˢ B) = ∑ i, rank (L i) B := by
  obtain ⟨T, hT⟩ := (Matroid.sum' L).exists_isBasis (univ ×ˢ B) (by
    rw [sum'_ground_eq]
    rintro ⟨i,x⟩ hx
    exact mem_iUnion.mpr ⟨i, x, hb i hx.2, rfl⟩)
  rw [rank_basis hT, slicing]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (sum'_isBasis_iff.mp hT) i
  have hh : Prod.mk i ⁻¹' (univ ×ˢ B) = B := by ext x; simp
  rw [hh] at h
  exact (rank_basis h).symm

lemma coverBound {L : ι → Matroid α} {P : ι → Set α}
    (hp : ∀ i, (L i).Indep (P i)) {T B : Set α} (hc : T ⊆ ⋃ i, P i) (h : T ⊆ B) :
    T.ncard ≤ ∑ i, rank (L i) B := by
  have sub : T ⊆ ⋃ i, P i ∩ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨i, hi, h hx⟩
  exact (ncard_le_ncard sub).trans ((ncard_iUnion_le_of_fintype _).trans
    (Finset.sum_le_sum fun i _ => indep_le_rank ((hp i).inter_right B) inter_subset_right))

lemma partitionBound {L : ι → Matroid α} {A T : Set α}
    (ht : T ⊆ A) (hp : Partitionable L T) (B : Set α) :
    T.ncard ≤ (∑ i, rank (L i) B) + (A \ B).ncard := by
  obtain ⟨P, hi, _, rfl⟩ := hp
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard (⋃ i, P i) B]
  exact add_le_add (coverBound hi inter_subset_left inter_subset_right)
    (ncard_le_ncard (sdiff_subset_sdiff_left ht))

/-- Intersect the direct sum with the matroid permitting one copy per element.
The dual set of columns consists of those entirely on the direct-sum side. -/
theorem partitionMinMax (L : ι → Matroid α) (A : Set α) (hA : ∀ i, A ⊆ (L i).E) :
    ∃ T B : Set α, T ⊆ A ∧ Partitionable L T ∧ B ⊆ A ∧
      T.ncard = (∑ i, rank (L i) B) + (A \ B).ncard ∧
      (∀ J ⊆ A, Partitionable L J → J.ncard ≤ T.ncard) ∧
      (∀ C ⊆ A, T.ncard ≤ (∑ i, rank (L i) C) + (A \ C).ncard) := by
  let X := (univ : Set ι) ×ˢ A
  let U := Matroid.sum' L ↾ X
  let V := ((freeOn A).comap (@Prod.snd ι α)) ↾ X
  obtain ⟨S, D, hs, hv, hd, he, _, _⟩ := matroidIntersection U V rfl
  obtain ⟨hi, hS⟩ := restrict_indep_iff.mp hs
  have hinj := (comap_indep_iff.mp (restrict_indep_iff.mp hv).1).2
  let T := Prod.snd '' S
  have ht : T ⊆ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS hp).2
  have hp : Partitionable L T := project hi hinj
  let F := Prod.snd '' (X \ D)
  let B := A \ F
  have hf : F ⊆ A := by
    rintro _ ⟨p, h, rfl⟩
    exact h.1.2
  have hu : (∑ i, rank (L i) B) ≤ rank U D := by
    rw [← rankCopies L B (fun i => sdiff_subset.trans (hA i))]
    change _ ≤ ((Matroid.sum' L ↾ X).eRk D).toNat
    rw [restrict_eRk_eq _ (show D ⊆ X from hd)]
    apply rank_mono
    intro p h
    by_contra h'
    exact h.2.2 ⟨p, ⟨⟨h.1, h.2.1⟩, h'⟩, rfl⟩
  have hv' : rank V (U.E \ D) = (A \ B).ncard := by
    change rank V (X \ D) = (A \ (A \ F)).ncard
    rw [sdiff_sdiff_cancel_left hf, rank, show V = ((freeOn A).comap Prod.snd) ↾ X from rfl,
      restrict_eRk_eq _ sdiff_subset, eRk_comap, eRk_freeOn hf, ncard_def]
  have he' : T.ncard = (∑ i, rank (L i) B) + (A \ B).ncard := by
    apply le_antisymm (partitionBound ht hp B)
    change _ ≤ (Prod.snd '' S).ncard
    rw [hinj.ncard_image, he, hv']
    exact Nat.add_le_add_right hu _
  refine ⟨T, B, ht, hp, sdiff_subset, he', ?_, fun C _ => partitionBound ht hp C⟩
  intro J hj hp'
  rw [he']
  exact partitionBound hj hp' B

theorem matroidPartition (L : ι → Matroid α) (A : Set α) (hA : ∀ i, A ⊆ (L i).E) :
    Partitionable L A ↔ ∀ B ⊆ A, B.ncard ≤ ∑ i, rank (L i) B := by
  constructor
  · rintro ⟨P, hi, _, rfl⟩ B hb
    exact coverBound hi hb Subset.rfl
  intro h
  obtain ⟨T, B, ht, hp, hb, he, _, _⟩ := partitionMinMax L A hA
  have := h B hb
  have := ncard_sdiff_add_ncard_of_subset hb
  exact eq_of_subset_of_ncard_le ht (by omega) ▸ hp

theorem matroidCover (L : ι → Matroid α) (A : Set α) (hA : ∀ i, A ⊆ (L i).E) :
    (∃ P : ι → Set α, (∀ i, (L i).Indep (P i)) ∧ A ⊆ ⋃ i, P i) ↔
      ∀ B ⊆ A, B.ncard ≤ ∑ i, rank (L i) B := by
  constructor
  · rintro ⟨P, hi, hp⟩ B hb
    exact coverBound hi (hb.trans hp) Subset.rfl
  intro h
  obtain ⟨P, hi, _, hp⟩ := (matroidPartition L A hA).mpr h
  exact ⟨P, hi, hp.ge⟩

end Edmonds
end StructuralGraphsAndMatroidFlow

