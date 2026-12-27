module

public import StructuralGraphsAndMatroidFlow.MatrAugment

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- The natural rank, used on finite sets. -/
noncomputable def rank (M : Matroid α) (S : Set α) := (M.eRk S).toNat

lemma rank_basis {S : Set α} (h : M.IsBasis I S) : rank M S = I.ncard := by
  rw [rank, h.eRk_eq_encard, ncard_def]

variable [Finite α]

lemma rank_mono (M : Matroid α) {S T : Set α} (h : S ⊆ T) : rank M S ≤ rank M T :=
  ENat.toNat_le_toNat (M.eRk_mono h) (eRk_ne_top_iff.mpr (RankFinite.isRkFinite T))

lemma indep_le_rank {S : Set α} (h : M.Indep I) (hS : I ⊆ S) : I.ncard ≤ rank M S := by
  rw [← rank_basis h.isBasis_self]
  exact rank_mono M hS

omit [Finite α] in
lemma rank_spanned {S : Set α} (hi : M.Indep I)
    (hc : ∀ x ∈ S \ I, x ∈ M.closure I ∧
      ∀ y ∈ I, x ∉ M.closure (I \ {y}) → y ∈ S) :
    rank M S = (I ∩ S).ncard := by
  apply rank_basis
  apply (hi.inter_right S).isBasis_of_subset_of_subset_closure inter_subset_right
  intro x hx
  by_cases hxI : x ∈ I
  · exact M.mem_closure_of_mem ⟨hxI, hx⟩ (inter_subset_left.trans hi.subset_ground)
  obtain ⟨hcl, hy⟩ := hc x ⟨hx, hxI⟩
  have hC := hi.fundCircuit_isCircuit hcl hxI
  apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x I))
  rintro y ⟨hyC, hne⟩
  have hyI := (mem_insert_iff.mp (M.fundCircuit_subset_insert x I hyC)).resolve_left hne
  have hx' := (hi.mem_fundCircuit_iff hcl hxI).mp hyC
  have ho := ((hi.sdiff {y}).insert_sdiff_indep_iff hyI).mp hx'
  exact ⟨hyI, hy y hyI (ho.resolve_right hxI).2⟩

lemma weakDuality (hi : M.Indep I) (hn : N.Indep I) (A : Set α) :
    I.ncard ≤ rank M A + rank N (M.E \ A) := by
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard I A]
  exact add_le_add (indep_le_rank (hi.inter_right A) inter_subset_right)
    (indep_le_rank (hn.sdiff A) (sdiff_subset_sdiff_left hi.subset_ground))

/-- At a stalled search, the unreachable and reachable halves are both spanned. -/
theorem tightCut (hi : M.Indep I) (hn : N.Indep I)
    (hstop : ∀ n, layer M N I n ⊆ N.closure I) :
    ∃ A ⊆ M.E, rank M A + rank N (M.E \ A) = I.ncard := by
  let R := {u | (∃ n, u ∈ layer M N I n) ∨
    (u ∈ I ∧ ∃ n, ∃ x ∈ layer M N I n, x ∉ N.closure (I \ {u}))}
  let A := M.E \ R
  have h1 : rank M A = (I ∩ A).ncard := by
    apply rank_spanned hi
    rintro x ⟨⟨hx, hxr⟩, hxi⟩
    constructor
    · by_contra h
      exact hxr (Or.inl ⟨0, by rw [layer_zero]; exact ⟨hx, h⟩⟩)
    · intro y hy he
      refine ⟨hi.subset_ground hy, ?_⟩
      rintro (⟨n, h⟩ | ⟨_, n, u, hu, huu⟩)
      · exact (layer_out hi h).2 hy
      · exact hxr (Or.inl ⟨n+1, by
          rw [layer_succ]
          exact ⟨⟨hx, hxi⟩, u, hu, y, hy, huu, he⟩⟩)
  have h2 : rank N (M.E \ A) = (I ∩ (M.E \ A)).ncard := by
    apply rank_spanned hn
    rintro x ⟨⟨hx, hxa⟩, hxi⟩
    have hr : x ∈ R := by
      by_contra h
      exact hxa ⟨hx, h⟩
    obtain ⟨n, h⟩ | ⟨h, _⟩ := hr
    · exact ⟨hstop n h, fun y hy he =>
        ⟨hi.subset_ground hy, fun h' => h'.2 (Or.inr ⟨hy, n, x, h, he⟩)⟩⟩
    exact (hxi h).elim
  have h3 : I ∩ (M.E \ A) = I \ A := by
    have := hi.subset_ground
    grind
  refine ⟨A, sdiff_subset, ?_⟩
  rw [h1, h2, h3, ncard_inter_add_ncard_sdiff_eq_ncard]

/-- Edmonds' intersection theorem with witnesses for both extrema. -/
theorem matroidIntersection (M N : Matroid α) (hE : M.E = N.E) :
    ∃ I A : Set α, M.Indep I ∧ N.Indep I ∧ A ⊆ M.E ∧
      I.ncard = rank M A + rank N (M.E \ A) ∧
      (∀ J, M.Indep J → N.Indep J → J.ncard ≤ I.ncard) ∧
      (∀ S ⊆ M.E, I.ncard ≤ rank M S + rank N (M.E \ S)) := by
  let F := {J | M.Indep J ∧ N.Indep J}
  obtain ⟨I, ⟨hi, hn⟩, hmax⟩ := (Set.toFinite F).exists_maximalFor ncard F
    ⟨∅, M.empty_indep, N.empty_indep⟩
  have hgreat (J : Set α) (hm : M.Indep J) (h : N.Indep J) : J.ncard ≤ I.ncard :=
    le_of_not_gt fun hlt => hlt.not_ge (hmax (show J ∈ F from ⟨hm, h⟩) hlt.le)
  have hstop (n : ℕ) : layer M N I n ⊆ N.closure I := by
    intro z hz
    by_contra h
    obtain ⟨J, hm, h', hj⟩ := augment hE hi ⟨n, z, hz, h⟩ hn
    exact hj.not_ge (hgreat J hm h')
  obtain ⟨A, ha, h⟩ := tightCut hi hn hstop
  exact ⟨I, A, hi, hn, ha, h.symm, hgreat, fun S _ => weakDuality hi hn S⟩

end Edmonds
end StructuralGraphsAndMatroidFlow

