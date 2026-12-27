import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {S : Finset Y}

def DistinctSums (M : Matrix X Y ℝ) (S : Finset Y) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, (∀ x, ∑ i ∈ A, M x i = ∑ i ∈ B, M x i) → A = B

def SpansByDifferences (M : Matrix X Y ℝ) (S : Finset Y) : Prop :=
  ∀ y, ∃ A B : Finset Y, A ⊆ S ∧ B ⊆ S ∧
    ∀ x, M x y = (∑ i ∈ A, M x i) - ∑ i ∈ B, M x i

theorem collision_on_insert [DecidableEq Y] (hS : DistinctSums M S) (y : Y)
    (h : ¬ DistinctSums M (insert y S)) :
    ∃ A B : Finset Y, A ⊆ S ∧ B ⊆ S ∧
      ∀ x, M x y = (∑ i ∈ A, M x i) - ∑ i ∈ B, M x i := by
  unfold DistinctSums at h
  push Not at h
  obtain ⟨A,hA,B,hB,e,ne⟩ := h
  have without (U : Finset Y) (hu : U ⊆ insert y S) (hy : y ∉ U) : U ⊆ S := by
    intro i hi
    exact (Finset.mem_insert.mp (hu hi)).resolve_left (by rintro rfl; contradiction)
  have erased (U : Finset Y) (hu : U ⊆ insert y S) : U.erase y ⊆ S :=
    without _ ((Finset.erase_subset _ _).trans hu) (Finset.notMem_erase _ _)
  by_cases ha : y ∈ A <;> by_cases hb : y ∈ B
  · have he : A.erase y = B.erase y := by
      apply hS _ (erased A hA) _ (erased B hB)
      intro x
      apply add_right_cancel (b := M x y)
      rw [Finset.sum_erase_add _ _ ha, Finset.sum_erase_add _ _ hb, e]
    apply False.elim ∘ ne
    calc
      A = insert y (A.erase y) := (Finset.insert_erase ha).symm
      _ = B := by rw [he, Finset.insert_erase hb]
  · refine ⟨B,A.erase y,without _ hB hb,erased A hA, fun x => ?_⟩
    rw [eq_sub_iff_add_eq, add_comm, Finset.sum_erase_add _ _ ha, e]
  · refine ⟨A,B.erase y,without _ hA ha,erased B hB, fun x => ?_⟩
    rw [eq_sub_iff_add_eq, add_comm, Finset.sum_erase_add _ _ hb, e]
  · exact False.elim (ne (hS _ (without _ hA ha) _ (without _ hB hb) e))

theorem exists_distinct_spanning [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ S : Finset Y, DistinctSums M S ∧ SpansByDifferences M S := by
  classical
  let good := Finset.univ.filter (DistinctSums M)
  have test (S) : S ∈ good ↔ DistinctSums M S := by simp [good]
  have h0 : DistinctSums M ∅ := by
    intro A hA B hB _
    rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hB]
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image good Finset.card ⟨∅,(test _).mpr h0⟩
  refine ⟨S,(test _).mp hS, fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact ⟨{y}, ∅, Finset.singleton_subset_iff.mpr hy, Finset.empty_subset _, by simp⟩
  · apply collision_on_insert ((test _).mp hS) y
    intro h
    have bad := hmax (insert y S) ((test _).mpr h)
    rw [Finset.card_insert_of_notMem hy] at bad
    exact Nat.not_succ_le_self _ bad

end LogRankSignedRectangleAndTensorSystems
