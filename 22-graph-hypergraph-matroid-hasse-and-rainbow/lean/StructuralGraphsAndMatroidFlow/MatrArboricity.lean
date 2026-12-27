module

public import StructuralGraphsAndMatroidFlow.MatrForest

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {V : Type*} {I A : Set α} {a b : α → V}

/-- Edge-disjoint forests using exactly the given labels in total. -/
def ForestCover (a b : α → V) (A : Set α) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set α, (∀ i, Forest a b (P i)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i, P i) = A

/-- All subgraph densities rounded up, together with the edgeless convention. -/
def densities (a b : α → V) (A : Set α) : Set ℕ :=
  insert 0 {d | ∃ X ⊆ A, ∃ W : Set V, used a b X ⊆ W ∧ 2 ≤ W.ncard ∧
    d = X.ncard ⌈/⌉ (W.ncard - 1)}

variable [Finite α] [Finite V]

theorem arboricityCriterion (ha : ∀ e ∈ A, a e ≠ b e) (k : ℕ) :
    ForestCover a b A k ↔ ∀ X ⊆ A, X.ncard ≤ k * forestLimit a b X := by
  let M := sparseMatroid A (forestLimit a b) (forestLimit_submodular a b)
  have h1 : ForestCover a b A k ↔ Partitionable (fun _ : Fin k => M) A := by
    constructor
    · rintro ⟨P, hp, hd, he⟩
      refine ⟨P, fun i => ?_, hd, he⟩
      have hs : P i ⊆ A := (subset_iUnion P i).trans he.le
      exact (forest_iff_sparse hs ha).mp (hp i)
    · rintro ⟨P, hp, hd, he⟩
      exact ⟨P, fun i => (forest_iff_sparse (sparseIndep.mp (hp i)).1 ha).mpr
        (hp i), hd, he⟩
  rw [h1, sparsePartition A _ (forestLimit_submodular a b) k Subset.rfl]
  constructor
  · intro h X hx
    simpa only [inter_eq_self_of_subset_right hx] using h.2 X hx
  intro h
  exact ⟨Subset.rfl, fun X hx => (ncard_le_ncard inter_subset_right).trans (h X hx)⟩

theorem arboricityBound (ha : ∀ e ∈ A, a e ≠ b e) (k : ℕ) :
    ForestCover a b A k ↔ ∀ d ∈ densities a b A, d ≤ k := by
  rw [arboricityCriterion ha]
  constructor
  · rintro h d (rfl | ⟨X, hx, W, hw, hw2, rfl⟩)
    · exact Nat.zero_le _
    rw [ceilDiv_le_iff_le_mul (by omega : 0 < W.ncard - 1), Nat.mul_comm]
    exact (h X hx).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (ncard_le_ncard hw) 1))
  intro h X hx
  rcases X.eq_empty_or_nonempty with rfl | hn
  · simp
  have h2 := twoEnds (a := a) (b := b) (fun e he => ha e (hx he)) hn
  have he : X.ncard ⌈/⌉ forestLimit a b X ≤ k :=
    h _ (Or.inr ⟨X, hx, used a b X, Subset.rfl, h2, rfl⟩)
  rw [ceilDiv_le_iff_le_mul (by unfold forestLimit; omega : 0 < forestLimit a b X),
    Nat.mul_comm] at he
  exact he

/-- Nash-Williams arboricity for finite loopless multigraphs. The two
extrema have a common witness, including when the edge set is empty. -/
theorem nashWilliams (ha : ∀ e ∈ A, a e ≠ b e) :
    ∃ k, IsLeast {i | ForestCover a b A i} k ∧ IsGreatest (densities a b A) k := by
  have hfin : (densities a b A).Finite := by
    let f := fun p : Set α × Set V => p.1.ncard ⌈/⌉ (p.2.ncard - 1)
    refine ((finite_range f).insert 0).subset ?_
    rintro d (rfl | ⟨X, _, W, _, _, rfl⟩)
    · exact mem_insert _ _
    exact Or.inr ⟨(X, W), rfl⟩
  obtain ⟨k, hk, hm⟩ := hfin.exists_maximal ⟨0, mem_insert _ _⟩
  have hmax : ∀ d ∈ densities a b A, d ≤ k :=
    fun _ hd => le_of_not_gt fun hh => hh.not_ge (hm hd hh.le)
  exact ⟨k, ⟨(arboricityBound ha k).mpr hmax,
    fun i hi => (arboricityBound ha i).mp hi k hk⟩, hk, fun _ hx => hmax _ hx⟩

theorem emptyArboricity (a b : α → V) : IsLeast {i | ForestCover a b ∅ i} 0 := by
  refine ⟨(arboricityCriterion (a := a) (b := b) (A := ∅) (by simp) 0).mpr ?_,
    fun i _ => Nat.zero_le i⟩
  intro X hx
  simp [subset_empty_iff.mp hx]

omit [Finite α] [Finite V] in
theorem loopObstruction {e : α} (he : e ∈ A) (hloop : a e = b e) (k : ℕ) :
    ¬ ForestCover a b A k := by
  rintro ⟨P, hp, _, h⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h.ge he)
  exact (hp i).1 e hi hloop

end Edmonds
end StructuralGraphsAndMatroidFlow

