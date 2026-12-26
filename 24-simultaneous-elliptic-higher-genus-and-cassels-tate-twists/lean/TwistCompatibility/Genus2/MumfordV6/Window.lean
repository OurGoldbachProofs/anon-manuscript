import TwistCompatibility.Genus2.MumfordV6.Perturbation

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {k a e : ℚ_[p]}
variable {i j : Fin 5}

def abscissa (a k : ℚ_[p]) : Ext k := ⟨a,1⟩

theorem abscissa_descent (he : e ≠ 0) (hk : ¬ IsSquare k) :
    descent r e (poly a k) = vector r (abscissa a k) := by
  have hz : (abscissa a k).im ≠ 0 := one_ne_zero
  simpa [abscissa] using center_descent (r := r) he hk hz

theorem near_root (hp : p ≠ 2)
    (hi : vector r (abscissa a k) i ≠ 0) : ‖a-r i‖^2 ≤ ‖k‖ := by
  by_contra! h
  apply hi
  rw [vector,norm_formula]
  change cl ((a-r i)^2-k*(1-0)^2) = 0
  rw [sub_zero,one_pow,mul_one]
  rw [← norm_pow] at h
  rw [dominates hp h,cl_square (norm_pos_iff.mp ((norm_nonneg _).trans_lt h)) (IsSquare.sq _)]

theorem distance_ge (hp : p ≠ 2) (hk : ¬ IsSquare k)
    (hi : vector r (abscissa a k) i ≠ vector r (abscissa a k) j) :
    ‖k‖ ≤ ‖r i-r j‖^2 := by
  by_contra! h
  let x := abscissa a k
  apply hi
  refine (same_class hp hk (x := x-algebraMap ℚ_[p] _ (r j))
    (y := x-algebraMap ℚ_[p] _ (r i)) ?_).2
  rw [sub_sub_sub_cancel_left,← map_sub,QuadraticAlgebra.norm_algebraMap,norm_pow,norm_sub_rev,
    norm_exact hp hk]
  refine h.trans_le (le_max_of_le_right ?_)
  change ‖k‖ ≤ ‖k‖*‖(1:ℚ_[p])-0‖^2
  simp

theorem distance_le (hp : p ≠ 2)
    (hi : vector r (abscissa a k) i ≠ 0) (hj : vector r (abscissa a k) j ≠ 0) :
    ‖r i-r j‖^2 ≤ ‖k‖ := by
  have he : ‖r i-r j‖ ≤ max ‖a-r j‖ ‖a-r i‖ := by
    simpa only [sub_sub_sub_cancel_left] using Elliptic.Odd.norm_sub_le (a-r j) (a-r i)
  refine ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))).mpr he).trans ?_
  rcases le_total ‖a-r j‖ ‖a-r i‖ with h|h
  · rw [max_eq_right h]
    exact near_root hp hi
  rw [max_eq_left h]
  exact near_root hp hj

/-- A nonzero, zero-sum vector has at least two nonzero coordinates and at
least two distinct coordinates. This bounds both ends of the norm search. -/
theorem anchors (z : Five) (hz : ∑ i, z i = 0) (hn : z ≠ 0) :
    ∃ i j l, j ≠ i ∧ i ≠ l ∧ z i ≠ 0 ∧ z j ≠ 0 ∧ z i ≠ z l := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨j,hj,h⟩ : ∃ j, j ≠ i ∧ z j ≠ 0 := by
    by_contra! he
    exact hi ((determined hz i).trans (Finset.sum_eq_zero fun j hj =>
      he j (Finset.mem_erase.mp hj).1))
  obtain ⟨l,hl⟩ : ∃ l, z i ≠ z l := by
    by_contra! he
    have hc : ∑ _ : Fin 5, z i = 0 := (Finset.sum_congr rfl (fun l _ => he l)).trans hz
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,twice] at hc
    exact hi hc
  exact ⟨i,j,l,hj,fun e => hl (congrArg z e),hi,h,hl⟩

theorem depth_le {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖y‖ ≤ ‖x‖) :
    x.valuation ≤ y.valuation := le_of_not_gt fun ht => (valuation_order hy hx ht).not_ge h

theorem window (hp : p ≠ 2) (hr : Function.Injective r) (hk : ¬ IsSquare k)
    (hz : ∑ i, vector r (abscissa a k) i = 0) (hn : vector r (abscissa a k) ≠ 0) :
    k.valuation ∈ Finset.Icc (2*low r) (2*high r) ∧ ∃ i, ‖a-r i‖^2 ≤ ‖k‖ := by
  obtain ⟨i,j,l,hj,hl,hi,h,h'⟩ := anchors _ hz hn
  have h₁ := distance_le hp hi h
  have h₂ := distance_ge hp hk h'
  rw [← norm_pow] at h₁ h₂
  have hv := depth_le (center hk) (pow_ne_zero _ (sub_ne_zero.mpr (hr.ne hj.symm))) h₁
  have hu := depth_le (pow_ne_zero _ (sub_ne_zero.mpr (hr.ne hl))) (center hk) h₂
  have ha : low r ≤ (r i-r l).valuation := Finset.min'_le _ _ (in_distances r hl)
  have hb : (r i-r j).valuation ≤ high r := Finset.le_max' _ _ (in_distances r hj.symm)
  rw [Padic.valuation_pow] at hv hu
  exact ⟨Finset.mem_Icc.mpr (by omega),i,near_root hp hi⟩

end TwistCompatibility.Genus2.MumfordV6.Quadratic
