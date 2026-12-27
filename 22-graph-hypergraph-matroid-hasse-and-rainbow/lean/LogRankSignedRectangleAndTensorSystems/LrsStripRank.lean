import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

noncomputable def block (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) :
    Matrix ↥A ↥B ℝ := M.submatrix Subtype.val Subtype.val

variable {M : Matrix X Y ℝ} {A a : Finset X} {B b : Finset Y}

theorem block_mono (M : Matrix X Y ℝ) (ha : a ⊆ A) (hb : b ⊆ B) :
    (block M a b).rank ≤ (block M A B).rank :=
  Matrix.rank_submatrix_le (block M A B)
    (fun i : ↥a => ⟨i.val,ha i.property⟩) (fun j : ↥b => ⟨j.val,hb j.property⟩)

theorem block_le [Fintype Y] (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) :
    (block M A B).rank ≤ M.rank := Matrix.rank_submatrix_le M _ _

theorem flat_rank (M : Matrix X Y ℝ) {v : ℝ}
    (h : ∀ i ∈ a, ∀ j ∈ b, M i j = v) : (block M a b).rank ≤ 1 := by
  have e : block M a b = Matrix.vecMulVec (fun _ => v) (fun _ => 1) := by
    ext i j
    exact (h i.val i.property j.val j.property).trans (mul_one v).symm
  rw [e]
  exact Matrix.rank_vecMulVec_le _ _

end LogRankSignedRectangleAndTensorSystems

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

theorem restriction_balance [Fintype X] (U : Submodule ℝ (X → ℝ))
    (f : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) :
    Module.finrank ℝ (U.map f) + Module.finrank ℝ (U ⊓ LinearMap.ker f : Submodule ℝ (X → ℝ)) =
      Module.finrank ℝ U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearMap.ker_comp, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_eq, U.range_subtype] at h
  exact h

theorem strip_rank_sum (M : Matrix X Y ℝ) {A a : Finset X} {B b : Finset Y}
    (ha : a ⊆ A) (hb : b ⊆ B) :
    (block M a B).rank + (block M A b).rank ≤
    (block M A B).rank + (block M a b).rank := by
  let f := LinearMap.funLeft ℝ ℝ (fun i : ↥a => (⟨i.val,ha i.property⟩ : ↥A))
  let U := fun s : Finset Y => Submodule.span ℝ (Set.range (block M A s).col)
  have hU : U b ≤ U B := by
    apply Submodule.span_mono
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.val,hb y.property⟩,rfl⟩
  have hr (s : Finset Y) : Module.finrank ℝ ((U s).map f) = (block M a s).rank := by
    dsimp only [U]
    rw [Submodule.map_span, ← Set.range_comp, Matrix.rank_eq_finrank_span_cols]
    rfl
  have h := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) hU)
  rw [inf_comm, inf_comm (LinearMap.ker f)] at h
  have h1 := restriction_balance (U B) f
  have h2 := restriction_balance (U b) f
  rw [hr] at h1 h2
  have hu (s : Finset Y) : Module.finrank ℝ (U s) = (block M A s).rank :=
    (Matrix.rank_eq_finrank_span_cols _).symm
  rw [hu] at h1 h2
  omega

theorem small_strip (M : Matrix X Y ℝ) {A a : Finset X} {B b : Finset Y} {v : ℝ} {r : ℕ}
    (ha : a ⊆ A) (hb : b ⊆ B) (h : ∀ i ∈ a, ∀ j ∈ b, M i j = v)
    (hr : (block M A B).rank ≤ r) :
    (block M a B).rank ≤ (r+1)/2 ∨ (block M A b).rank ≤ (r+1)/2 := by
  have := strip_rank_sum M ha hb
  have := flat_rank M h
  omega

end LogRankSignedRectangleAndTensorSystems
