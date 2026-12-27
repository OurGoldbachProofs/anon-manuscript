module

public import StructuralGraphsAndMatroidFlow.MatrPartition

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- Upper bounds on all intersections with subsets of the ground set. -/
def Sparse (E : Set α) (f : Set α → ℕ) (I : Set α) : Prop :=
  I ⊆ E ∧ ∀ S ⊆ E, (I ∩ S).ncard ≤ f S

/-- Submodularity is needed only on overlapping sets. -/
def IntersectingSubmodular (f : Set α → ℕ) : Prop :=
  ∀ S T, (S ∩ T).Nonempty → f (S ∩ T) + f (S ∪ T) ≤ f S + f T

variable [Finite α] {E J : Set α} {f : Set α → ℕ}

lemma tightUnion (hf : IntersectingSubmodular f) (hi : Sparse E f I)
    {S T : Set α} (hs : S ⊆ E) (ht : T ⊆ E)
    (h : (S ∩ T).Nonempty) (h1 : (I ∩ S).ncard = f S) (h2 : (I ∩ T).ncard = f T) :
    (I ∩ (S ∪ T)).ncard = f (S ∪ T) := by
  have he := ncard_inter_add_ncard_union (I ∩ S) (I ∩ T)
  rw [← inter_union_distrib_left, show (I ∩ S) ∩ (I ∩ T) = I ∩ (S ∩ T) by grind] at he
  have := hf S T h
  have := hi.2 (S ∩ T) (inter_subset_left.trans hs)
  have := hi.2 (S ∪ T) (union_subset hs ht)
  omega

omit [Finite α] in
lemma tightWitness (hi : Sparse E f I) {x : α} (hx : x ∈ E)
    (h : ¬ Sparse E f (insert x I)) :
    ∃ S ⊆ E, x ∈ S ∧ (I ∩ S).ncard = f S := by
  have h' : ¬ ∀ S ⊆ E, (insert x I ∩ S).ncard ≤ f S :=
    fun hh => h ⟨insert_subset hx hi.1, hh⟩
  push Not at h'
  obtain ⟨S, hs, hh⟩ := h'
  have := hi.2 S hs
  by_cases hxs : x ∈ S
  · rw [insert_inter_of_mem hxs] at hh
    have := ncard_insert_le x (I ∩ S)
    exact ⟨S, hs, hxs, by omega⟩
  rw [insert_inter_of_notMem hxs] at hh
  omega

lemma splitCount {R S : Set α} (h : S ⊆ R) (J : Set α) :
    (J ∩ (R \ S)).ncard + (J ∩ S).ncard = (J ∩ R).ncard := by
  rw [show J ∩ (R \ S) = (J ∩ R) \ (J ∩ S) by grind]
  exact ncard_sdiff_add_ncard_of_subset (inter_subset_inter_right _ h)

/-- Remove maximal tight blocks. All tight sets meeting such a block lie
inside it, so witnesses disjoint from the block survive the removal. -/
lemma tightEstimate (hf : IntersectingSubmodular f) (hi : Sparse E f I)
    {k : ℕ} (hj : Sparse E (fun X => k * f X) J) (R : Set α) (hr : R ⊆ E)
    (hw : ∀ x ∈ J ∩ R, x ∉ I → ∃ S ⊆ R, x ∈ S ∧ (I ∩ S).ncard = f S) :
    (J ∩ R).ncard ≤ k * (I ∩ R).ncard := by
  by_cases hk : k = 0
  · simpa only [hk, zero_mul] using hj.2 R hr
  by_cases hs : J ∩ R ⊆ I
  · exact (ncard_le_ncard (show J ∩ R ⊆ I ∩ R from fun _ h => ⟨hs h, h.2⟩)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))
  obtain ⟨x, hx, hxi⟩ := Set.not_subset.mp hs
  obtain ⟨U, hu, hxu, hU⟩ := hw x hx hxi
  let F := {S : Set α | S ⊆ R ∧ x ∈ S ∧ (I ∩ S).ncard = f S}
  obtain ⟨S, ⟨hsr, hxs, hS⟩, hm⟩ := (Set.toFinite F).exists_maximal
    (show F.Nonempty from ⟨U, hu, hxu, hU⟩)
  have hw' : ∀ y ∈ J ∩ (R \ S), y ∉ I →
      ∃ T ⊆ R \ S, y ∈ T ∧ (I ∩ T).ncard = f T := by
    rintro y ⟨hy, hyr, hys⟩ h
    obtain ⟨T, ht, hyt, hT⟩ := hw y ⟨hy, hyr⟩ h
    refine ⟨T, ?_, hyt, hT⟩
    intro a ha
    refine ⟨ht ha, fun has => hys ?_⟩
    have hh := tightUnion hf hi (hsr.trans hr) (ht.trans hr) ⟨a, has, ha⟩ hS hT
    exact hm (show S ∪ T ∈ F from ⟨union_subset hsr ht, Or.inl hxs, hh⟩)
      subset_union_left (Or.inr hyt)
  have ih := tightEstimate hf hi hj (R \ S) (sdiff_subset.trans hr) hw'
  have hsub := hj.2 S (hsr.trans hr)
  change (J ∩ S).ncard ≤ k * f S at hsub
  rw [← splitCount hsr J, ← splitCount hsr I, Nat.mul_add, hS]
  exact add_le_add ih hsub
termination_by R.ncard
decreasing_by exact ncard_lt_ncard ⟨sdiff_subset, fun h => (h hx.2).2 hxs⟩

lemma sparseBound (hf : IntersectingSubmodular f) (hi : Sparse E f I)
    {k : ℕ} (hj : Sparse E (fun X => k * f X) J)
    (h : ∀ x ∈ J, x ∉ I → ¬ Sparse E f (insert x I)) : J.ncard ≤ k * I.ncard := by
  have ht := tightEstimate hf hi hj E Subset.rfl
    (fun x hx hxi => tightWitness hi (hj.1 hx.1) (h x hx.1 hxi))
  rwa [inter_eq_self_of_subset_left hi.1, inter_eq_self_of_subset_left hj.1] at ht

/-- The independence system cut out by a nonnegative intersecting
submodular upper bound is a matroid. -/
noncomputable def sparseMatroid (E : Set α) (f : Set α → ℕ)
    (hf : IntersectingSubmodular f) : Matroid α :=
  (IndepMatroid.ofFinite (Set.toFinite E) (Sparse E f)
    ⟨empty_subset _, by simp⟩
    (fun _ _ hj h => ⟨h.trans hj.1, fun S hs =>
      (ncard_le_ncard (inter_subset_inter_left S h)).trans (hj.2 S hs)⟩)
    (by
      intro I J hi hj hlt
      by_contra! h
      have hh := sparseBound (k := 1) hf hi (by simpa using hj : Sparse E (fun X => 1 * f X) J) h
      exact hlt.not_ge (by simpa using hh))
    (fun _ h => h.1)).matroid

lemma sparseIndep {hf : IntersectingSubmodular f} :
    (sparseMatroid E f hf).Indep I ↔ Sparse E f I := Iff.rfl

/-- Iterated copies simply multiply the bound. -/
theorem sparsePartition (E : Set α) (f : Set α → ℕ) (hf : IntersectingSubmodular f)
    (k : ℕ) {A : Set α} (ha : A ⊆ E) :
    Partitionable (fun _ : Fin k => sparseMatroid E f hf) A ↔
      Sparse E (fun X => k * f X) A := by
  let M := sparseMatroid E f hf
  rw [matroidPartition _ A (fun _ => ha)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  constructor
  · refine fun h => ⟨ha, fun S hs => ?_⟩
    obtain ⟨B, hb⟩ := M.exists_isBasis S hs
    have hB := (sparseIndep.mp hb.indep).2 S hs
    rw [inter_eq_self_of_subset_left hb.subset] at hB
    have hle : rank M S ≤ f S := by rw [rank_basis hb]; exact hB
    exact (h _ inter_subset_left).trans
      (Nat.mul_le_mul_left k ((rank_mono M inter_subset_right).trans hle))
  intro h S hs
  obtain ⟨B, hb⟩ := M.exists_isBasis S (hs.trans ha)
  rw [rank_basis hb]
  apply sparseBound hf (sparseIndep.mp hb.indep) (k := k)
  · exact ⟨hs.trans ha, fun T ht =>
      (ncard_le_ncard (inter_subset_inter_left T hs)).trans (h.2 T ht)⟩
  intro x hx hxi hin
  exact hxi (hb.mem_of_insert_indep hx hin)

end Edmonds
end StructuralGraphsAndMatroidFlow

