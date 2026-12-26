import AlgebraicLifting.Convex.Minkowski

/-! Determinant expansion for general real zonotopes. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Function
variable [DecidableEq ι]

theorem coeff_cons {n : ℕ} (P Q : Set (Fin (n+1) → ℝ)) :
    mixedCoeff P Q 1 = mixedVolume (Fin.cons Q (fun _ : Fin n => P) :
      Fin (n+1) → Set (Fin (n+1) → ℝ)) := by
  rw [coeff_one _ _ 0]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

theorem minkowski_first_fin {n : ℕ} {P Q : Set (Fin (n+1) → ℝ)}
    (p : Body P) (q : Body Q) :
    let m := n+1
    (m:ℝ) * volume.real P ^ (((m:ℝ)-1)/m) * volume.real Q ^ (1/(m:ℝ)) ≤
      mixedVolume (Fin.cons Q (fun _ : Fin n => P) :
        Fin (n+1) → Set (Fin (n+1) → ℝ)) := by
  rw [← coeff_cons]
  have h := minkowski_first p q
  rw [Fintype.card_fin] at h
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.self_le_factorial _)) (by positivity)) (by positivity)

theorem minkowski_second_fin {n : ℕ} {P Q : Set (Fin (n+2) → ℝ)}
    (p : Body P) (q : Body Q) :
    (↑(Nat.factorial (n+2)):ℝ) * volume.real P *
        mixedVolume (Fin.cons Q (Fin.cons Q (fun _ : Fin n => P)) :
          Fin (n+2) → Set (Fin (n+2) → ℝ)) ≤
      mixedVolume (Fin.cons Q (fun _ : Fin (n+1) => P) :
        Fin (n+2) → Set (Fin (n+2) → ℝ)) ^ 2 := by
  have e : pattern P Q {0,1} =
      (Fin.cons Q (Fin.cons Q (fun _ : Fin n => P)) : Fin (n+2) → Set (Fin (n+2) → ℝ)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [pattern]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [pattern]
      | succ j =>
        have hn : j.succ.succ ≠ (1 : Fin (n+2)) := by
          intro h
          rw [← Fin.succ_zero_eq_one] at h
          exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        simp [pattern,hn]
  have he := mixedCoeff_card P Q {0,1}
  rw [e,card_pair (by simp : (0 : Fin (n+2)) ≠ 1)] at he
  have h := minkowski_second p q (by simp)
  rwa [Fintype.card_fin,he,coeff_cons] at h

omit [Fintype ι] [DecidableEq ι] in
theorem Body.segment (v : ι → ℝ) : Body (_root_.segment ℝ 0 v) := by
  refine ⟨?_,convex_segment _ _,⟨_,left_mem_segment ℝ 0 v⟩⟩
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

omit [DecidableEq ι] in
theorem hull_edge (v : ι → ℕ) : hull {0,v} = segment ℝ 0 (embed v) := by
  classical
  simp [hull,show embed (0 : ι → ℕ) = 0 by ext; simp [embed],convexHull_pair]

theorem mixed_real_segments (v : ι → ι → ℝ) :
    mixedVolume (fun i => segment ℝ 0 (v i)) = |(Matrix.of (fun i j => v j i)).det| := by
  let A := Matrix.of (fun i j => v j i)
  have he (i : ι) : embed (Pi.single i 1) = Pi.single i 1 := by
    ext k
    simp [embed,Pi.single_apply]
  have him (i : ι) : Matrix.toLin' A '' hull {0,Pi.single i 1} = segment ℝ 0 (v i) := by
    rw [hull_edge,he,← convexHull_pair, LinearMap.image_convexHull]
    simp only [Set.image_pair,map_zero,Matrix.toLin'_apply,Matrix.mulVec_single_one,
      convexHull_pair]
    rfl
  simp_rw [← him, mixedVolume_linear, mixedVolume_axes, mul_one, LinearMap.det_toLin']
  rfl

def zonotope {α : Type} [Fintype α] (v : α → ι → ℝ) : Set (ι → ℝ) :=
  ∑ j, segment ℝ 0 (v j)

omit [Fintype ι] [DecidableEq ι] in
theorem zonotope_body {α : Type} [Fintype α] (v : α → ι → ℝ) :
    Body (zonotope v) := Body.sum _ (fun i => Body.segment (v i)) _

/-- The column choices are independent, with different finite index sets
per summand. Neither spanning nor general position is required. -/
theorem mixed_zonotopes {α : ι → Type} [∀ i, Fintype (α i)]
    (v : ∀ i, α i → ι → ℝ) :
    mixedVolume (fun i => zonotope (v i)) =
      ∑ r : ∀ i, α i, |(Matrix.of (fun i j => v j (r j) i)).det| := by
  unfold zonotope
  rw [mixed_sum (fun i j => segment ℝ 0 (v i j)) (fun _ _ => Body.segment _)]
  simp_rw [mixed_real_segments]

theorem mixed_integer_zonotopes {α : ι → Type} [∀ i, Fintype (α i)]
    (v : ∀ i, α i → ι → ℤ) :
    mixedVolume (fun i => zonotope (fun j k => (v i j k : ℝ))) =
      ∑ r : ∀ i, α i, |((Matrix.of (fun i j => v j (r j) i)).det : ℝ)| := by
  rw [mixed_zonotopes]
  refine sum_congr rfl fun r _ => ?_
  rw [Int.cast_det]
  rfl

end AlgebraicLifting.Convex
