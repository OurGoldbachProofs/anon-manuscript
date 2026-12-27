import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y Z : Type} [Fintype Y]

theorem factor_by_columns (M : Matrix X Y ℝ) (N : Matrix X Z ℝ)
    (h : Set.range N.col ⊆ Submodule.span ℝ (Set.range M.col)) :
    ∃ B : Matrix Y Z ℝ, N = M * B := by
  have he (z : Z) : ∃ v, M.mulVecLin v = N.col z := by
    change N.col z ∈ LinearMap.range M.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact h (Set.mem_range_self z)
  choose a ha using he
  refine ⟨Matrix.of (fun y z => a z y), ?_⟩
  ext x z
  exact (congrFun (ha z) x).symm

theorem column_frame (M : Matrix X Y ℝ) :
    ∃ C : Matrix X (Fin M.rank) ℝ, LinearIndependent ℝ C.col ∧
      Submodule.span ℝ (Set.range C.col) = Submodule.span ℝ (Set.range M.col) := by
  obtain ⟨R,hR,hr,hli⟩ := exists_linearIndependent ℝ (Set.range M.col)
  let := ((Set.finite_range M.col).subset hR).fintype
  have dim : Fintype.card R = M.rank := by
    rw [← finrank_span_eq_card hli, Matrix.rank_eq_finrank_span_cols, ← hr, Subtype.range_val]
  let e := (Fintype.equivFinOfCardEq dim).symm
  refine ⟨Matrix.of (fun x i => (e i).val x), hli.comp e e.injective, ?_⟩
  change Submodule.span ℝ (Set.range (Subtype.val ∘ e)) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ, Subtype.range_val, hr]

theorem rank_factor [Fintype X] (M : Matrix X Y ℝ) :
    (∃ C : Matrix X (Fin M.rank) ℝ, ∃ B : Matrix (Fin M.rank) Y ℝ, M = C * B) ∧
    (∃ P : Matrix (Fin M.rank) X ℝ, ∃ Q : Matrix Y (Fin M.rank) ℝ, P * M * Q = 1) := by
  obtain ⟨C,hc,he⟩ := column_frame M
  obtain ⟨B,hb⟩ := factor_by_columns C M (by rw [he]; exact Submodule.subset_span)
  obtain ⟨Q,hq⟩ := factor_by_columns M C (by rw [← he]; exact Submodule.subset_span)
  have hi (i : Fin M.rank) : ∃ v, Matrix.vecMul v C =
      (1 : Matrix (Fin M.rank) (Fin M.rank) ℝ).row i :=
    LinearIndependent.vecMul_surjective hc _
  choose f hf using hi
  refine ⟨⟨C,B,hb⟩,⟨Matrix.of f,Q,?_⟩⟩
  rw [Matrix.mul_assoc, ← hq]
  ext i j
  exact congrFun (hf i) j

end LogRankSignedRectangleAndTensorSystems
