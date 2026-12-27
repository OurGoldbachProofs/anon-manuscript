import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {d : ℕ}

noncomputable def crossTable (A : X → Finset (Fin d)) (B : Y → Finset (Fin d)) :
    Matrix X Y ℝ := Matrix.of fun x y => ((A x ∩ B y).card : ℝ)

theorem cross_table_sum (A : X → Finset (Fin d)) (B : Y → Finset (Fin d)) :
    crossTable A B = ∑ i, tile {x | i ∈ A x} {y | i ∈ B y} := by
  ext x y
  rw [Matrix.sum_apply]
  have e : Finset.univ.filter (fun i => i ∈ A x ∧ i ∈ B y) = A x ∩ B y := by
    ext i
    simp
  change ((A x ∩ B y).card : ℝ) = _
  rw [← e, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : i ∈ A x <;> by_cases hy : i ∈ B y <;>
    simp [tile_apply, bit, Set.indicator, hx, hy]

theorem sumTiles_iff_cross : HasSumTiles M d ↔
    ∃ A : X → Finset (Fin d), ∃ B : Y → Finset (Fin d), M = crossTable A B := by
  classical
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨fun x => Finset.univ.filter (fun i => x ∈ a i),
      fun y => Finset.univ.filter (fun i => y ∈ b i), ?_⟩
    rw [cross_table_sum]
    simpa using e
  · rintro ⟨A,B,rfl⟩
    exact ⟨_,_,cross_table_sum A B⟩

theorem cross_rank_le [Fintype Y] (A : X → Finset (Fin d)) (B : Y → Finset (Fin d)) :
    (crossTable A B).rank ≤ d :=
  rank_le_signedTiles (signed_of_sumTiles (sumTiles_iff_cross.mpr ⟨A,B,rfl⟩))

noncomputable def affineTable (u v : ℝ) (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => u + v * M x y

theorem affine_rank_le [Fintype Y] (h : HasSumTiles M d) (u v : ℝ) :
    (affineTable u v M).rank ≤ d + 1 := by
  obtain ⟨a,b,e⟩ := h
  let L : Matrix X (Option (Fin d)) ℝ :=
    Matrix.of fun x i => Option.elim i u (fun j => v * bit (a j) x)
  let R : Matrix (Option (Fin d)) Y ℝ :=
    Matrix.of fun i y => Option.elim i 1 (fun j => bit (b j) y)
  have he : affineTable u v M = L * R := by
    rw [e]
    ext x y
    simp only [L, R, affineTable, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_option,
      Matrix.sum_apply, tile_apply, Finset.mul_sum]
    simp [mul_assoc]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq (by simp))

theorem cross_normalize [Fintype Y] (A : X → Finset (Fin d)) (B : Y → Finset (Fin d))
    {a b : ℕ} (h : ∀ x y, (A x ∩ B y).card = a ∨ (A x ∩ B y).card = b) :
    ∃ N : Matrix X Y ℝ, Binary N ∧ N.rank ≤ d + 1 ∧
      crossTable A B = affineTable a ((b : ℝ) - a) N := by
  let v : ℝ := b - (a : ℝ)
  let M := crossTable A B
  let N := affineTable (-(a : ℝ) * v⁻¹) v⁻¹ M
  have hh (x : X) (y : Y) : M x y = a ∨ M x y = b := by
    rcases h x y with hx|hx
    · exact Or.inl (congrArg Nat.cast hx)
    · exact Or.inr (congrArg Nat.cast hx)
  refine ⟨N,?_,affine_rank_le (sumTiles_iff_cross.mpr ⟨A,B,rfl⟩) _ _,?_⟩
  · intro x y
    change -(a : ℝ) * v⁻¹ + v⁻¹ * M x y = 0 ∨ -(a : ℝ) * v⁻¹ + v⁻¹ * M x y = 1
    rcases hh x y with ha|hb
    · left
      rw [ha]
      ring
    · rw [hb, show -(a : ℝ) * v⁻¹ + v⁻¹ * (b : ℝ) = v⁻¹ * v by unfold v; ring]
      by_cases hv : v = 0
      · simp [hv]
      · exact Or.inr (inv_mul_cancel₀ hv)
  · ext x y
    change M x y = (a : ℝ) + v * (-(a : ℝ) * v⁻¹ + v⁻¹ * M x y)
    by_cases hv : v = 0
    · have he : (b : ℝ) = a := sub_eq_zero.mp hv
      rcases hh x y with hx|hx <;> simp [hv,hx,he]
    · rw [mul_add, ← mul_assoc v (-(a : ℝ)), mul_right_comm v, mul_inv_cancel₀ hv,
        ← mul_assoc, mul_inv_cancel₀ hv]
      ring

end LogRankSignedRectangleAndTensorSystems
