import Mathlib

namespace TwistCompatibility.Elliptic
open Submodule Module
open scoped Classical

variable {ι V : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Rank is taken after pooling all the available vectors, including repeated options. -/
noncomputable def pool (K : Type) [Field K] [Module K V] (C : ι → Finset V) (J : Finset ι) :=
  span K (↑(J.biUnion C) : Set V)

instance poolFinite (C : ι → Finset V) (J : Finset ι) : Module.Finite K (pool K C J) := by
  unfold pool
  infer_instance

theorem inPool {C : ι → Finset V} {J : Finset ι} {i : ι} {v : V}
    (hi : i ∈ J) (hv : v ∈ C i) : v ∈ pool K C J :=
  subset_span (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)

theorem pool_le {C : ι → Finset V} {J : Finset ι} {U : Submodule K V}
    (h : ∀ i ∈ J, ∀ v ∈ C i, v ∈ U) : pool K C J ≤ U := by
  apply span_le.mpr
  intro v hv
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hv
  exact h i hi v hi'

def RankHall (K : Type) [Field K] [Module K V] (C : ι → Finset V) : Prop :=
  ∀ J : Finset ι, J.card ≤ finrank K (pool K C J)

noncomputable def drop (C : ι → Finset V) (i : ι) (v : V) (j : ι) :=
  if j = i then (C j).erase v else C j

/-- If two deletions in a column both violate Hall, their deficient sets
contradict submodularity. No quotient-space choice is needed. -/
theorem canDrop {C : ι → Finset V} (h : RankHall K C) (i : ι) {x y : V} (hne : x ≠ y) :
    RankHall K (drop C i x) ∨ RankHall K (drop C i y) := by
  by_contra! bad
  unfold RankHall at bad
  push Not at bad
  obtain ⟨⟨S,hS⟩,⟨T,hT⟩⟩ := bad
  have hi : i ∈ S := by
    by_contra hn
    apply (not_lt.mpr ((h S).trans (finrank_mono _))) hS
    exact pool_le fun j hj v hv => inPool hj (by simpa [drop, show j ≠ i by grind] using hv)
  have hj : i ∈ T := by
    by_contra hn
    apply (not_lt.mpr ((h T).trans (finrank_mono _))) hT
    exact pool_le fun j hj v hv => inPool hj (by simpa [drop, show j ≠ i by grind] using hv)
  let U := pool K (drop C i x) S
  let W := pool K (drop C i y) T
  have hu : pool K C (S ∪ T) ≤ U ⊔ W := by
    apply pool_le
    intro j hst v hv
    by_cases he : j = i
    · subst j
      by_cases hx : v = x
      · exact mem_sup_right (inPool hj (by simp [drop, hx, hne, hx ▸ hv]))
      · exact mem_sup_left (inPool hi (by simp [drop, hx, hv]))
    rcases Finset.mem_union.mp hst with h' | h'
    · exact mem_sup_left (inPool h' (by simpa [drop, he] using hv))
    · exact mem_sup_right (inPool h' (by simpa [drop, he] using hv))
  have hw : pool K C ((S ∩ T).erase i) ≤ U ⊓ W := by
    apply pool_le
    intro j hj' v hv
    obtain ⟨ne, hj''⟩ := Finset.mem_erase.mp hj'
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hj''
    exact ⟨inPool hs (by simpa [drop, ne] using hv), inPool ht (by simpa [drop, ne] using hv)⟩
  have a := (h _).trans (finrank_mono hu)
  have b := (h _).trans (finrank_mono hw)
  rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hj⟩)] at b
  have c := finrank_sup_add_finrank_inf_eq U W
  have d := Finset.card_union_add_card_inter S T
  change finrank K U < S.card at hS
  change finrank K W < T.card at hT
  omega

variable [Fintype ι]

theorem linearSDR (C : ι → Finset V) :
    (∃ v : ι → V, (∀ i, v i ∈ C i) ∧ LinearIndependent K v) ↔ RankHall K C := by
  constructor
  · rintro ⟨v,hv,hl⟩ J
    have a := linearIndependent_iff_card_eq_finrank_span.mp
      (hl.comp (Subtype.val : ↥J → ι) Subtype.val_injective)
    rw [Fintype.card_coe] at a
    rw [a]
    apply finrank_mono
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact inPool i.property (hv i)
  intro h
  suffices ∀ n : ℕ, ∀ D : ι → Finset V, (∑ i, (D i).card) = n → RankHall K D →
      ∃ v : ι → V, (∀ i, v i ∈ D i) ∧ LinearIndependent K v from this _ C rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn hd
    have nonempty (i : ι) : (D i).Nonempty := by
      by_contra he
      have hu := hd {i}
      have eq : pool K D {i} = ⊥ := by
        apply eq_bot_iff.mpr
        apply pool_le
        intro j hj x hx
        obtain rfl := Finset.mem_singleton.mp hj
        exact (he ⟨x,hx⟩).elim
      simp [eq] at hu
    choose v hv using nonempty
    by_cases he : ∀ i, ∀ x ∈ D i, x = v i
    · refine ⟨v,hv,linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
      have ht : pool K D Finset.univ ≤ span K (Set.range v) := by
        apply pool_le
        intro i _ x hx
        exact subset_span ⟨i,(he i x hx).symm⟩
      have : Module.Finite K (span K (Set.range v)) := Module.Finite.span_of_finite K (Set.finite_range v)
      simpa only [Finset.card_univ, Set.finrank] using (hd Finset.univ).trans (finrank_mono ht)
    push Not at he
    obtain ⟨i,x,hx,ne⟩ := he
    obtain ⟨y,hy,hall⟩ : ∃ y ∈ D i, RankHall K (drop D i y) := by
      rcases canDrop hd i ne with l|r
      · exact ⟨x,hx,l⟩
      · exact ⟨v i,hv i,r⟩
    have sub (j : ι) : drop D i y j ⊆ D j := by
      unfold drop
      split
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.refl _
    have small : (∑ j, (drop D i y j).card) < n := by
      rw [← hn]
      apply Finset.sum_lt_sum (fun j _ => Finset.card_le_card (sub j))
      exact ⟨i,Finset.mem_univ _, by simpa [drop] using Finset.card_erase_lt_of_mem hy⟩
    obtain ⟨w,hw,hl⟩ := ih _ small _ rfl hall
    exact ⟨w,fun j => sub j (hw j),hl⟩

end TwistCompatibility.Elliptic
