import AlgebraicLifting.LogConcave.FanSummand

/-! Simultaneous regularization of any finite family of finite convex hulls. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

variable {α : Type}

theorem hull_sum (P : α → Set (V n)) (hp : ∀ i, ∃ S : Set (V n), S.Finite ∧ convexHull ℝ S = P i)
    (hz : ∀ i, 0 ∈ P i) (a : Finset α) :
    (∃ S : Set (V n), S.Finite ∧ convexHull ℝ S = ∑ i ∈ a, P i) ∧ 0 ∈ ∑ i ∈ a, P i := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨⟨{0},Set.finite_singleton _,convexHull_singleton _⟩,Set.mem_zero.mpr rfl⟩
  | @insert i a hi ih =>
    obtain ⟨⟨S,hs,he⟩,hu⟩ := ih
    obtain ⟨T,ht,hf⟩ := hp i
    rw [sum_insert hi]
    refine ⟨⟨T+S,ht.add hs,by rw [convexHull_add,he,hf]⟩,?_⟩
    simpa using Set.add_mem_add (hz i) hu

theorem joint_hull [Fintype α] (P : α → Set (V n))
    (hp : ∀ i, ∃ S : Set (V n), S.Finite ∧ convexHull ℝ S = P i)
    (hz : ∀ i, 0 ∈ P i) :
    ∃ W : Set (V n), Enclosed W ∧ ∀ i, ∃ Q, W = P i + Q := by
  classical
  let e (j : Fin (n+1)) : V n := Pi.single j 1
  let B := insert (0 : V n) (Set.range e ∪ Set.range (fun j => -e j))
  have hb : B.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  obtain ⟨⟨S,hs,he⟩,hu⟩ := hull_sum P hp hz univ
  let W : Set (V n) := (∑ i, P i) + convexHull ℝ B
  have hm : B ⊆ W := (subset_convexHull ℝ _).trans (Set.subset_add_right _ hu)
  refine ⟨W,⟨⟨S+B,hs.add hb,by rw [convexHull_add,he]⟩,
    hm (Set.mem_insert _ _), fun j => hm (Set.mem_insert_of_mem _ (Or.inl ⟨j,rfl⟩)),
    fun j => hm (Set.mem_insert_of_mem _ (Or.inr ⟨j,rfl⟩))⟩,fun i => ?_⟩
  exact ⟨(∑ j ∈ univ.erase i, P j) + convexHull ℝ B,
    by rw [← add_assoc,add_sum_erase _ _ (mem_univ i)]⟩

end AlgebraicLifting.LogConcave.Fan

namespace AlgebraicLifting.LogConcave

open AlgebraicLifting.Convex

/-- One fixed auxiliary polytope works for all summands, at every positive scale. -/
theorem regularize {n : ℕ} {α : Type} [Fintype α] (P : α → Set (Fin (n+1) → ℝ))
    (hp : ∀ i, ∃ S : Set (Fin (n+1) → ℝ), S.Finite ∧ convexHull ℝ S = P i)
    (hz : ∀ i, 0 ∈ P i) : Regularization P := by
  obtain ⟨W,hW,hw⟩ := Fan.joint_hull P hp hz
  refine Fan.regularize_summands P (fun i => ?_) hz hW hw
  obtain ⟨S,hs,he⟩ := hp i
  exact ⟨he ▸ hs.isCompact_convexHull ℝ,he ▸ convex_convexHull ℝ _,0,hz i⟩

end AlgebraicLifting.LogConcave
