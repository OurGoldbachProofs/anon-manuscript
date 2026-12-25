import AlgebraicLifting.MixedVolume.BlockVolume

/-! # The standard simplex and independent row dilations -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MeasureTheory
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Convex hull of the origin and the coordinate vectors. -/
def unitSimplex (ι : Type) [Fintype ι] [DecidableEq ι] : Set (ι → ℝ) :=
  hull (insert 0 (univ.image (fun i => Pi.single i 1)))

theorem blockPoly_simplex :
    blockPoly (fun _ : ι => ()) (fun _ => 1) = unitSimplex ι := by
  have he : (fun _ : Unit => 1) = (Pi.single () 1 : Unit → ℕ) := by
    ext j
    cases j
    simp
  rw [he, blockSingle_hull]
  simp [unitSimplex]

theorem simplex_dilate (r : ℕ) :
    (r : ℝ) • unitSimplex ι = blockPoly (fun _ : ι => ()) (fun _ => r) := by
  rw [← blockPoly_simplex]
  by_cases h : r = 0
  · subst r
    rw [Nat.cast_zero, Set.zero_smul_set ⟨0, zero_mem_blockPoly _ _⟩]
    exact (blockPoly_zero _).symm
  rw [blockPoly_scale _ _ (Nat.pos_of_ne_zero h)]
  simp

theorem simplex_volume :
    volume.real (unitSimplex ι) = 1 / ((Fintype.card ι).factorial : ℝ) := by
  have h := blockPowers_sum (fun _ : ι => ())
  simp only [Fintype.sum_unique] at h
  rw [← blockPoly_simplex, blockVolume]
  simp [h]

theorem mixedVolume_dilated_simplex (d : ι → ℕ) :
    mixedVolume (fun i => (d i : ℝ) • unitSimplex ι) = ∏ i, (d i : ℝ) := by
  let τ := fun _ : ι => ()
  let r := fun i (_ : Unit) => d i
  have hm : multihomCoeff τ r = ∏ i, d i := by
    rw [multihomCoeff_assignments, Fintype.sum_unique,
      show (default : ι → Unit) = τ from Subsingleton.elim .., ite_eq_left rfl]
  simp_rw [simplex_dilate]
  rw [mixedVolume_blocks τ r, hm, Nat.cast_prod]

theorem mixedVolume_unitSimplex : mixedVolume (fun _ => unitSimplex ι) = 1 := by
  simpa using mixedVolume_dilated_simplex (fun _ : ι => 1)

end AlgebraicLifting.MixedVolume
