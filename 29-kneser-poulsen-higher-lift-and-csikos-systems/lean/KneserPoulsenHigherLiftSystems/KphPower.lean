import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def power (p : E) (w : ℝ) (x : E) := ‖x-p‖^2-w

theorem power_plane (p q x : E) (w v : ℝ) :
    power p w x - power q v x =
      2 * inner ℝ x (q-p) + (‖p‖^2 - w) - (‖q‖^2-v) := by
  unfold power
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_right]
  ring

theorem bisector (p q x : E) (w v : ℝ) :
    power p w x = power q v x ↔
      2 * inner ℝ x (q-p) = (‖q‖^2-v) - (‖p‖^2-w) := by
  constructor <;> intro h <;> linarith only [h,power_plane p q x w v]

omit [InnerProductSpace ℝ E] in
theorem shift_fixed (p q x : E) (w v s : ℝ) :
    power p (w+s) x ≤ power q (v+s) x ↔ power p w x ≤ power q v x := by
  unfold power
  constructor <;> intro h <;> linarith

theorem gap_affine (p q x y : E) (w v a b : ℝ) (h : a+b=1) :
    power p w (a • x + b • y) - power q v (a • x + b • y) =
      a*(power p w x - power q v x) + b*(power p w y - power q v y) := by
  rw [power_plane,power_plane,power_plane,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,show b = 1-a by linarith only [h]]
  ring

def cell {ι : Type*} (p : ι → E) (w : ι → ℝ) (i : ι) : Set E :=
  {x | ∀ j, power (p i) (w i) x ≤ power (p j) (w j) x}

theorem cell_convex {ι : Type*} (p : ι → E) (w : ι → ℝ) (i : ι) :
    Convex ℝ (cell p w i) := by
  intro x hx y hy a b ha hb hab j
  apply sub_nonpos.mp
  rw [gap_affine _ _ _ _ _ _ _ _ hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (hx j)))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (hy j)))

theorem cell_section {ι : Type*} (p : ι → E) (w : ι → ℝ) (i : ι) (S : AffineSubspace ℝ E) :
    Convex ℝ (cell p w i ∩ (S : Set E)) :=
  (cell_convex p w i).inter S.convex

theorem strict_segment (p q x y : E) (hx : dist x p ≤ dist x q)
    (hy : dist y p < dist y q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : a+b=1) :
    dist (a • x + b • y) p < dist (a • x + b • y) q := by
  have h1 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hx
  have h2 := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hy
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm] at h1 h2 ⊢
  have he := gap_affine p q x y 0 0 a b hs
  simp only [power,sub_zero] at he
  apply sub_neg.mp
  rw [he]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h1))
    (mul_neg_of_pos_of_neg hb (sub_neg.mpr h2))

namespace Ratio

def inset (p x : E) := (31/32:ℝ) • x + (1/32:ℝ) • p

theorem inset_dist (p x : E) : dist (inset p x) x = dist p x / 32 := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : inset p x - x = (1/32:ℝ) • (p-x) := by unfold inset; module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)]
  ring

omit [InnerProductSpace ℝ E] in
theorem interior_ball {p q y : E} {R : ℝ} (hs : 16*R < dist p q)
    (hy : dist y p ≤ 8*R) : dist y p < dist y q := by
  linarith only [dist_triangle p y q,dist_comm y p,hs,hy]

theorem inset_nearer {p q x y : E} {R : ℝ} (hs : 16*R < dist p q)
    (hx : dist x p ≤ dist x q) (hy : y ∈ Metric.closedBall (inset p x) (R/4)) :
    dist y p < dist y q := by
  let z := (32:ℝ) • (y-inset p x) + p
  have hz : dist z p ≤ 8*R := by
    unfold z
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    linarith only [hy]
  have he : y = (31/32:ℝ) • x + (1/32:ℝ) • z := by unfold z inset; module
  rw [he]
  exact strict_segment _ _ _ _ hx (interior_ball hs hz) (by norm_num) (by norm_num) (by norm_num)

end Ratio

end KneserPoulsenHigherLiftSystems
