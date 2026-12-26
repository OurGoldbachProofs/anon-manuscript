import AlgebraicLifting.HStar.Stanley
import AlgebraicLifting.MixedVolume.BlockSimplex

/-! Normalized volume one and the standard simplex in every dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

open MeasureTheory

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem normalized_one (hP : IntegralHull P) (hi : (interior P).Nonempty)
    (hv : (Fintype.card ι).factorial * volume.real P = 1) :
    hStar P = 1 := by
  have hs := (sum_volume hP hi).trans hv
  have hn := hi.mono interior_subset
  have hc := coeff_zero hP hn
  have h0 : 0 ∈ range (dim P + 1) := mem_range.mpr (Nat.succ_pos _)
  rw [← add_sum_erase _ _ h0,hc,add_eq_left] at hs
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => stanley hP hn i)).mp hs
  ext i
  rw [Polynomial.coeff_one]
  split_ifs with hi₀
  · subst i; exact hc
  by_cases h : i ≤ dim P
  · exact he i (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
  exact coeff_eq_zero_of_natDegree_lt ((degree P).trans_lt (not_le.mp h))

theorem standard_simplex (ι : Type) [Fintype ι] [DecidableEq ι] :
    hStar (unitSimplex ι) = 1 := by
  let V : Finset (ι → ℕ) := insert 0 (univ.image (fun i => Pi.single i 1))
  let f : (ι → ℕ) → ι → ℤ := fun v i => v i
  have hP : IntegralHull (unitSimplex ι) := by
    refine ⟨f '' (V : Set _), V.finite_toSet.image _,?_⟩
    rw [Set.image_image,show (fun x => embedZ (f x)) = embed from
      funext fun x => funext fun i => Int.cast_natCast _]
    rfl
  have hc : Convex ℝ (unitSimplex ι) := convex_convexHull _ _
  have hi : (interior (unitSimplex ι)).Nonempty := by
    by_contra! he
    have h := simplex_volume (ι := ι)
    rw [Measure.real,← measure_interior_of_null_frontier (hc.addHaar_frontier volume),
      he,measure_empty,ENNReal.toReal_zero] at h
    exact (show 0 < 1 / ((Fintype.card ι).factorial : ℝ) by positivity).ne h
  exact normalized_one hP hi (by rw [simplex_volume]; field_simp)

end AlgebraicLifting.HStar
