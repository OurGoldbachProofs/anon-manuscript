import AlgebraicLifting.MixedVolume.BlockVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Boxes, segments and small mixed-volume certificates -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MeasureTheory
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem blockPoly_box (d : ι → ℕ) : blockPoly id d = Set.Icc 0 (embed d) := by
  ext x
  refine and_congr_right fun _ => ?_
  have he (j : ι) : (∑ i : {i // id i = j}, x i) = x j := by
    rw [sum_eq_single (⟨j, rfl⟩ : {i // id i = j})]
    · exact fun k _ hk => (hk (Subtype.ext k.property)).elim
    · exact fun h => (h (mem_univ _)).elim
  simp_rw [he]
  rfl

theorem multihomCoeff_permanent (d : ι → ι → ℕ) :
    multihomCoeff id d = (Matrix.of d).permanent := by
  have h := permBlockSum id d
  simp only [blockPowers_apply, id, Fintype.card_subtype_eq, Nat.factorial_one,
    prod_const_one, mul_one] at h
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  exact h.symm

/-- Every row box may have different edge lengths, including zero. -/
theorem mixedVolume_boxes (d : ι → ι → ℕ) :
    mixedVolume (fun i => Set.Icc 0 (embed (d i))) = ((Matrix.of d).permanent : ℝ) := by
  simp_rw [← blockPoly_box, mixedVolume_blocks, multihomCoeff_permanent]

theorem mixedVolume_trilinear :
    mixedVolume (fun _ : Fin 3 => Set.Icc 0 (embed (fun _ : Fin 3 => 1))) = 6 := by
  rw [mixedVolume_boxes (fun _ _ => 1)]
  norm_num [Matrix.permanent, Fintype.card_perm, Nat.factorial]

/-- The partition of four variables into two pairs. -/
def pairs : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem mixedVolume_bilinear :
    mixedVolume (fun _ : Fin 4 => blockPoly pairs (fun _ => 1)) = 6 := by
  let d : Fin 4 → Fin 2 → ℕ := fun _ _ => 1
  have h := permBlockSum pairs d
  have hc (j : Fin 2) : blockPowers pairs j = 2 := by
    rw [blockPowers_apply]
    fin_cases j <;> decide
  norm_num [d, hc, Fintype.card_perm, Nat.factorial] at h
  rw [mixedVolume_blocks pairs d]
  exact_mod_cast (show multihomCoeff pairs d = 6 by unfold d; omega)

omit [DecidableEq ι] in
theorem mixedVolume_linear (P : ι → Set (ι → ℝ)) (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    mixedVolume (fun i => L '' P i) = |LinearMap.det L| * mixedVolume P := by
  rw [mixedVolume, mixedVolume, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← Set.image_finsetSum, Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Measure.real, mul_left_comm]

/-- The unit axis segments have mixed volume one. -/
theorem mixedVolume_axes :
    mixedVolume (fun i : ι => hull {0, Pi.single i 1}) = 1 := by
  let d : ι → ι → ℕ := fun i => Pi.single i 1
  have he (i) : hull {0, Pi.single i 1} = Set.Icc 0 (embed (d i)) := by
    rw [← blockPoly_box, blockSingle_hull]
    simp [Finset.filter_eq']
  have hd : Matrix.of d = 1 := by
    ext i j
    simp [d, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp_rw [he, mixedVolume_boxes, hd, Matrix.permanent_one, Nat.cast_one]

/-- A square family of segments has mixed volume the absolute
determinant of the matrix of endpoints. -/
theorem mixedVolume_segments (v : ι → ι → ℕ) :
    mixedVolume (fun i => hull {0, v i}) =
      |(Matrix.of (fun i j => (v j i : ℝ))).det| := by
  let A := Matrix.of (fun i j => (v j i : ℝ))
  have hz : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
  have he (i : ι) : embed (Pi.single i 1) = Pi.single i 1 := by
    ext k
    simp [embed, Pi.single_apply]
  have him (i : ι) : Matrix.toLin' A '' hull {0, Pi.single i 1} = hull {0, v i} := by
    rw [hull, LinearMap.image_convexHull, hull]
    simp only [coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton, hz, he,
      map_zero, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  simp_rw [← him, mixedVolume_linear, mixedVolume_axes, mul_one, LinearMap.det_toLin']
  rfl

/-- Newton polytopes of the equations `Xᵢ ∏ⱼ Xⱼ = 1`, in all dimensions. -/
theorem mixedVolume_productSystem :
    mixedVolume (fun i : ι => hull {0, (1 : ι → ℕ) + Pi.single i 1}) =
      1 + (Fintype.card ι : ℝ) := by
  rw [mixedVolume_segments]
  have he : Matrix.of (fun i j : ι => (((1 + Pi.single j 1 : ι → ℕ) i : ℕ) : ℝ)) =
      1 + Matrix.replicateCol Unit (fun _ : ι => (1 : ℝ)) * Matrix.replicateRow Unit (fun _ : ι => (1 : ℝ)) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, Matrix.mul_apply, add_comm]
  rw [he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, abs_of_nonneg (show 0 ≤ 1 + (Fintype.card ι : ℝ) by positivity)]

theorem mixedVolume_productSystem_three :
    mixedVolume (fun i : Fin 3 => hull {0, (1 : Fin 3 → ℕ) + Pi.single i 1}) = 4 := by
  norm_num [mixedVolume_productSystem]

end AlgebraicLifting.MixedVolume
