import LogRankSignedRectangleAndTensorSystems.LrsCMixed
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} [Fintype I]

noncomputable def spectralEntry (σ : I → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i, σ i * u i * v i

noncomputable def spectralDelta (σ u u' : I → ℝ) (i : I) : ℝ :=
  σ i * (u i - u' i) / 2

theorem leftContrast (σ u u' v : I → ℝ) :
    (∑ i, spectralDelta σ u u' i * v i) =
    (spectralEntry σ u v - spectralEntry σ u' v) / 2 := by
  unfold spectralEntry spectralDelta
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem rightContrast (σ u v v' : I → ℝ) :
    (∑ i, spectralDelta σ v v' i * u i) =
    (spectralEntry σ u v - spectralEntry σ u v') / 2 := by
  unfold spectralEntry spectralDelta
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

-- Singular values may vanish. A zero mode contributes zero on both sides.
theorem inverseContrast (σ u u' v v' : I → ℝ) :
    (∑ i, spectralDelta σ u u' i / σ i * spectralDelta σ v v' i) =
      (spectralEntry σ u v - spectralEntry σ u' v -
        spectralEntry σ u v' + spectralEntry σ u' v') / 4 := by
  unfold spectralEntry spectralDelta
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : σ i = 0
  · simp [h]
  · field_simp
    ring

theorem spectralMixedIdentity [Fintype X] [Fintype Y] (σ : I → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (signs : ∀ t z, spectralEntry σ (u t) (v z) ^ 2 = 1)
    (x : X) (y : Y) (c : X → ℝ) (d : Y → ℝ) :
    let a := fun t => spectralDelta σ (u x) (u t)
    let b := fun z => spectralDelta σ (v y) (v z)
    let h := fun t => ∑ i, a t i * v y i
    let l := fun z => ∑ i, b z i * u x i
    let w := fun t z => ∑ i, a t i / σ i * b z i
    (∑ t, c t * h t) * (∑ z, d z * l z) +
      spectralEntry σ (u x) (v y) * anchorPair c d w +
      2 * anchorPair c d (fun t z => w t z ^ 2) =
    2 * anchorPair c d (fun t z => h t * w t z) +
      2 * anchorPair c d (fun t z => l z * w t z) := by
  have H := signTableMixed (S := Matrix.of fun t z => spectralEntry σ (u t) (v z))
    signs x y c d
  intro a b h l w
  have hw : w = fun t z => (spectralEntry σ (u x) (v y) - spectralEntry σ (u t) (v y) -
      spectralEntry σ (u x) (v z) + spectralEntry σ (u t) (v z)) / 4 :=
    funext fun t => funext fun z => inverseContrast _ _ _ _ _
  have hh : h = fun t => (spectralEntry σ (u x) (v y) - spectralEntry σ (u t) (v y)) / 2 :=
    funext fun t => leftContrast _ _ _ _
  have hl : l = fun z => (spectralEntry σ (u x) (v y) - spectralEntry σ (u x) (v z)) / 2 :=
    funext fun z => rightContrast _ _ _ _
  rw [hh, hl, hw]
  exact H

end LogRankSignedRectangleAndTensorSystems
