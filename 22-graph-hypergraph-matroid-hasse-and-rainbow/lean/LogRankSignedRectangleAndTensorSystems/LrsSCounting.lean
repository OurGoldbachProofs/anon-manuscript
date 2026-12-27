import LogRankSignedRectangleAndTensorSystems.LrsSIndependent
import LogRankSignedRectangleAndTensorSystems.LrsSLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {S : Finset Y}

theorem row_sum_test (a b : Finset Y) {R : Set (Y → ℝ)}
    (hs : Submodule.span ℝ R = Submodule.span ℝ (Set.range M.row))
    (he : ∀ f ∈ R, ∑ y ∈ a, f y = ∑ y ∈ b, f y) (x : X) :
    ∑ y ∈ a, M x y = ∑ y ∈ b, M x y := by
  have hx : M.row x ∈ Submodule.span ℝ R := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self x)
  change ∑ y ∈ a, M.row x y = ∑ y ∈ b, M.row x y
  generalize M.row x = v at hx ⊢
  induction hx using Submodule.span_induction with
  | mem f hf => exact he f hf
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, Finset.sum_add_distrib, hf, hg]
  | smul t f _ hf => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf]

theorem binary_sum_code {f : Y → ℝ} (hf : ∀ y, f y = 0 ∨ f y = 1)
    {a : Finset Y} (ha : a ⊆ S) :
    ∃ i : Fin (S.card + 1), (i.val : ℝ) = ∑ y ∈ a, f y := by
  classical
  refine ⟨⟨(a.filter (fun y => f y = 1)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_le_card ha))⟩, ?_⟩
  change ((a.filter (fun y => f y = 1)).card : ℝ) = _
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases hf i with h|h <;> simp [h]

-- The encoding uses actual rows of the original matrix, even when
-- the selected columns span only a proper subspace.
theorem distinct_count [Fintype X] [Fintype Y] (h : Binary M) (hs : DistinctSums M S) :
    2 ^ S.card ≤ (S.card + 1) ^ M.rank := by
  classical
  obtain ⟨R,hR,hr,hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  let := ((Set.finite_range M.row).subset hR).fintype
  have dim : Fintype.card R = M.rank := by
    rw [← finrank_span_eq_card hli, Matrix.rank_eq_finrank_span_row, ← hr,
      Subtype.range_val]
  have code (a : ↥S.powerset) (f : R) :
      ∃ i : Fin (S.card + 1), (i.val : ℝ) = ∑ y ∈ a.val, f.val y := by
    apply binary_sum_code _ (Finset.mem_powerset.mp a.property)
    obtain ⟨x,hx⟩ := hR f.property
    rw [← hx]
    exact h x
  choose c hc using code
  have hi : Function.Injective c := by
    intro a b e
    apply Subtype.ext
    apply hs _ (Finset.mem_powerset.mp a.property) _ (Finset.mem_powerset.mp b.property)
    apply row_sum_test _ _ hr
    intro f hf
    exact (hc a ⟨f,hf⟩).symm.trans ((congrArg (fun g : R → Fin (S.card + 1) =>
      ((g ⟨f,hf⟩).val : ℝ)) e).trans (hc b ⟨f,hf⟩))
  simpa only [Fintype.card_fun, Fintype.card_fin, dim, Fintype.card_coe,
    Finset.card_powerset] using Fintype.card_le_of_injective c hi

theorem distinct_size [Fintype X] [Fintype Y] (h : Binary M) (hs : DistinctSums M S) :
    S.card ≤ (2 * Nat.clog 2 M.rank + 2) * M.rank :=
  subset_entropy_bound (distinct_count h hs)

end LogRankSignedRectangleAndTensorSystems

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}

theorem binary_col_count (h : Binary M) : Nat.card (Set.range M.col) ≤ 2 ^ M.rank := by
  classical
  obtain ⟨R,hR,hr,hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  let := ((Set.finite_range M.row).subset hR).fintype
  let := (Set.finite_range M.col).fintype
  have dim : Fintype.card R = M.rank := by
    rw [← finrank_span_eq_card hli, Matrix.rank_eq_finrank_span_row, ← hr, Subtype.range_val]
  have rep (c : Set.range M.col) : ∃ y, M.col y = c.val := c.property
  choose p hp using rep
  let code := fun (c : Set.range M.col) (f : R) => decide (f.val (p c) = 1)
  have hi : Function.Injective code := by
    intro a b e
    apply Subtype.ext
    rw [← hp a, ← hp b]
    ext x
    have eq : ∀ f ∈ R, ∑ i ∈ ({p a} : Finset Y), f i = ∑ i ∈ ({p b} : Finset Y), f i := by
      intro f hf
      have he := congrFun e ⟨f,hf⟩
      change decide (f (p a) = 1) = decide (f (p b) = 1) at he
      obtain ⟨u,rfl⟩ := hR hf
      simp only [Finset.sum_singleton, Matrix.row_apply] at he ⊢
      rcases h u (p a) with h1|h1 <;> rcases h u (p b) with h2|h2 <;>
        simp [h1,h2] at he ⊢
    simpa using row_sum_test _ _ hr eq x
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fun, Fintype.card_bool, dim] using Fintype.card_le_of_injective code hi

theorem binary_row_count (h : Binary M) : Nat.card (Set.range M.row) ≤ 2 ^ M.rank := by
  simpa only [Matrix.col_transpose, Matrix.rank_transpose] using
    binary_col_count (M := M.transpose) (fun i j => h j i)

end LogRankSignedRectangleAndTensorSystems
