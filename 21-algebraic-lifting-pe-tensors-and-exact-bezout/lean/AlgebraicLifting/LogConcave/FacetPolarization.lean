import AlgebraicLifting.LogConcave.FacetDerivative

/-! Differentiate the finite polarization. The lower-dimensional offset
is the current facet, which disappears by translation of the top difference. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

theorem mixed_cons_diff (X : Set (Fin (n+1) → ℝ))
    (A : Fin n → Set (Fin (n+1) → ℝ)) :
    mixedVolume (Fin.cons X A) = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ (n-s.card) *
        (volume.real (X + ∑ j ∈ s, A j) - volume.real (∑ j ∈ s, A j)) := by
  have he : (univ : Finset (Fin (n+1))) = insert 0 (univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases <;> simp
  have hn (s : Finset (Fin n)) : 0 ∉ s.image Fin.succ := by simp
  rw [mixedVolume,he,sum_powerset_insert (hn univ),powerset_image,← sum_add_distrib,
    sum_image (image_injective (Fin.succ_injective n)).injOn]
  apply sum_congr rfl
  intro s _
  have hs := card_le_univ s
  rw [Fintype.card_fin] at hs
  rw [sum_insert (hn s),card_insert_of_notMem (hn s),
    card_image_of_injective _ (Fin.succ_injective n),sum_image (Fin.succ_injective n).injOn,
    Fintype.card_fin,Nat.add_sub_add_right,show n+1-s.card = n-s.card+1 by omega,pow_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

theorem Chamber.sum_with {D : Chamber n ρ} {h : ρ → ℝ} (hh : h ∈ D.C)
    {α : Type} {g : α → ρ → ℝ} (hg : ∀ j, g j ∈ D.C) (s : Finset α) :
    h + ∑ j ∈ s, g j ∈ D.C ∧ D.K (h + ∑ j ∈ s, g j) = D.K h + ∑ j ∈ s, D.K (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hh]
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,add_left_comm,add_left_comm (D.K h)]
    exact ⟨D.add (hg j) ih.1,(D.sum_eq (hg j) ih.1).trans (congrArg _ ih.2)⟩

namespace Facet

variable {D : Chamber n ρ} {e : FacetCoordinates n} {i : ρ} {h k : ρ → ℝ}
  (he : ∀ t y, D.L i (e (t,y)) = t)

include he

theorem sum_with (hh : h ∈ D.C)
    {g : Fin n → ρ → ℝ} (hg : ∀ j, g j ∈ D.C) (s : Finset (Fin n)) :
    face D e i (h + ∑ j ∈ s, g j) = face D e i h + ∑ j ∈ s, face D e i (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,add_left_comm,add_left_comm (face D e i h),
      add he (hg j) (Chamber.sum_with hh hg s).1,ih]

variable [DecidableEq ρ] [Fintype ρ] {g : Fin n → ρ → ℝ}

theorem summand_derivative (hh : h ∈ D.C) (hg : ∀ j, g j ∈ D.C) (s : Finset (Fin n)) :
    HasDerivWithinAt (fun t => volume.real (D.K (move h i t) + ∑ j ∈ s, D.K (g j)))
      (facetFactor e * volume.real (face D e i h + ∑ j ∈ s, face D e i (g j)))
      (Set.Ioi 0) 0 := by
  have H := volume_derivative he (Chamber.sum_with hh hg s).1
  rw [sum_with he hh hg s] at H
  refine H.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [(eventually_move hh i).filter_mono nhdsWithin_le_nhds] with t ht
    have hm : move (h + ∑ j ∈ s, g j) i t = move h i t + ∑ j ∈ s, g j := by
      rw [move,move,add_right_comm]
    rw [hm,(Chamber.sum_with ht hg s).2]
  rw [move_zero,move_zero,(Chamber.sum_with hh hg s).2]

theorem mixed_derivative (hh : h ∈ D.C) (hg : ∀ j, g j ∈ D.C) :
    HasDerivWithinAt (fun t => mixedVolume (Fin.cons (D.K (move h i t)) (fun j => D.K (g j))))
      (facetFactor e * mixedVolume (fun j => face D e i (g j))) (Set.Ioi 0) 0 := by
  have hx := (body he hh).1
  have hA (j) := (body he (hg j)).1
  rw [← offset_eq _ hA hx,offset,Finset.mul_sum]
  simp only [mixed_cons_diff,Fintype.card_fin]
  refine HasDerivWithinAt.fun_sum ?_
  intro s _
  rw [mul_left_comm]
  exact ((summand_derivative he hh hg s).sub_const _).const_mul _

end Facet

end AlgebraicLifting.LogConcave
