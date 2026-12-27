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
variable {α : Type*} {V : Type*} {I A : Set α} {a b : α → V}

/-- Endpoints of an edge family. Different labels may have the same endpoints. -/
def used (a b : α → V) (X : Set α) : Set V := a '' X ∪ b '' X

def incident (a b : α → V) (X : Set α) (v : V) : Set α :=
  {e ∈ X | a e = v ∨ b e = v}

/-- Leaf characterization of a forest, explicitly excluding loops. -/
def Forest (a b : α → V) (I : Set α) : Prop :=
  (∀ e ∈ I, a e ≠ b e) ∧ ∀ X ⊆ I, X.Nonempty → ∃ v, (incident a b X v).ncard = 1

noncomputable def forestLimit (a b : α → V) (X : Set α) := (used a b X).ncard - 1

lemma incident_nonempty {v : V} :
    (incident a b I v).Nonempty ↔ v ∈ used a b I := by
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩

lemma used_mono (a b : α → V) : Monotone (used a b) :=
  fun _ _ h => union_subset_union (image_mono h) (image_mono h)

variable [Finite V]

lemma forestLimit_submodular (a b : α → V) :
    IntersectingSubmodular (forestLimit a b) := by
  rintro S T ⟨e, he⟩
  have hs : 0 < (used a b S).ncard := (ncard_pos (Set.toFinite _)).mpr ⟨a e, Or.inl ⟨e, he.1, rfl⟩⟩
  have ht : 0 < (used a b T).ncard := (ncard_pos (Set.toFinite _)).mpr ⟨a e, Or.inl ⟨e, he.2, rfl⟩⟩
  have hi : 0 < (used a b (S ∩ T)).ncard :=
    (ncard_pos (Set.toFinite _)).mpr ⟨a e, Or.inl ⟨e, he, rfl⟩⟩
  have hu : 0 < (used a b (S ∪ T)).ncard :=
    (ncard_pos (Set.toFinite _)).mpr ⟨a e, Or.inl ⟨e, Or.inl he.1, rfl⟩⟩
  have h1 : used a b (S ∪ T) = used a b S ∪ used a b T := by
    simp only [used, image_union]
    grind
  have h2 : used a b (S ∩ T) ⊆ used a b S ∩ used a b T :=
    subset_inter ((used_mono _ _) inter_subset_left) ((used_mono _ _) inter_subset_right)
  have h3 := ncard_le_ncard h2
  have h4 := ncard_inter_add_ncard_union (used a b S) (used a b T)
  unfold forestLimit
  rw [← h1] at h4
  omega

lemma twoEnds (h : ∀ e ∈ A, a e ≠ b e) (hn : A.Nonempty) : 1 < (used a b A).ncard := by
  obtain ⟨e, he⟩ := hn
  exact (one_lt_ncard (Set.toFinite _)).mpr ⟨a e, Or.inl ⟨e, he, rfl⟩, b e, Or.inr ⟨e, he, rfl⟩, h e he⟩

variable [Finite α]

lemma leafCount (h : Forest a b I) (X : Set α) (hs : X ⊆ I) :
    X.ncard ≤ forestLimit a b X := by
  rcases X.eq_empty_or_nonempty with h0 | hn
  · simp [h0]
  obtain ⟨v, hv⟩ := h.2 X hs hn
  obtain ⟨e, he⟩ := ncard_eq_one.mp hv
  have hp : e ∈ incident a b X v := he.symm ▸ mem_singleton e
  have hsub : used a b (X \ {e}) ⊂ used a b X := by
    refine ⟨used_mono a b sdiff_subset, fun h' => ?_⟩
    have hh := h' (incident_nonempty.mp ⟨e, hp⟩)
    obtain ⟨f, ⟨hf, hne⟩, hvf⟩ := incident_nonempty.mpr hh
    exact hne (he ▸ (show f ∈ incident a b X v from ⟨hf, hvf⟩))
  have ih := leafCount h (X \ {e}) (sdiff_subset.trans hs)
  have := ncard_lt_ncard hsub
  have := ncard_sdiff_singleton_add_one hp.1
  have := twoEnds (a := a) (b := b) (fun e he' => h.1 e (hs he')) hn
  unfold forestLimit at *
  omega
termination_by X.ncard
decreasing_by exact ncard_lt_ncard ⟨sdiff_subset, fun h' => (h' hp.1).2 rfl⟩

omit [Finite V] in
lemma degreeSumLe (a b : α → V) (X : Set α) [Fintype V] :
    ∑ v, (incident a b X v).ncard ≤ X.ncard + X.ncard := by
  let F := (fun e => (a e, e)) '' X ∪ (fun e => (b e, e)) '' X
  have hF (v : V) : incident a b X v = Prod.mk v ⁻¹' F := by
    ext e
    simp only [incident, mem_ofPred_eq, mem_preimage, F, mem_union, mem_image, Prod.mk.injEq]
    grind
  simp_rw [hF]
  rw [← slicing]
  exact (ncard_union_le _ _).trans (add_le_add ncard_image_le ncard_image_le)

lemma leafOfCount (a b : α → V) (X : Set α) (hn : X.Nonempty)
    (hl : X.ncard ≤ forestLimit a b X) :
    ∃ v, (incident a b X v).ncard = 1 := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! hh
  have h2 (v : V) (hv : v ∈ (used a b X).toFinset) :
      2 ≤ (incident a b X v).ncard := by
    have hp : 0 < (incident a b X v).ncard := (ncard_pos (Set.toFinite _)).mpr
      (incident_nonempty.mpr (mem_toFinset.mp hv))
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hp (hh v).symm)
  have h3 : (used a b X).ncard * 2 ≤ X.ncard + X.ncard := by
    rw [ncard_eq_toFinset_card', ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum h2).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)).trans (degreeSumLe a b X))
  have hp := (ncard_pos (Set.toFinite X)).mpr hn
  unfold forestLimit at hl
  omega

lemma forest_iff_sparse (hi : I ⊆ A) (ha : ∀ e ∈ A, a e ≠ b e) :
    Forest a b I ↔ Sparse A (forestLimit a b) I := by
  constructor
  · intro h
    refine ⟨hi, fun X _ => (leafCount h _ inter_subset_left).trans ?_⟩
    exact Nat.sub_le_sub_right (ncard_le_ncard (used_mono a b inter_subset_right)) _
  intro h
  refine ⟨fun e he => ha e (hi he), fun X hx hn => leafOfCount a b X hn ?_⟩
  simpa only [inter_eq_self_of_subset_right hx] using h.2 X (hx.trans hi)

end Edmonds
end StructuralGraphsAndMatroidFlow

