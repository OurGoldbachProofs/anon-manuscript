module
public import ExpandersDiscrepancyAndTucker.WalkRotation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

namespace Rotation
variable {D B : Type} [Fintype D] [Fintype B] (G : Rotation V D) (H : Rotation D B)

def form (r t : ℝ) (x y : V × D → ℝ) : ℝ :=
  r * dot x y - t * dot x (G.swap y)

theorem form_pos {r t : ℝ} (h : |t| ≤ r) (x : V × D → ℝ) : 0 ≤ G.form r t x x := by
  have b := schwarz x (G.swap x)
  rw [G.isometry,Real.mul_self_sqrt (size_nn _)] at b
  rw [form, self,sub_nonneg]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h b (abs_nonneg _) (h.trans' (abs_nonneg _)))

theorem form_sym (r t : ℝ) (x y : V × D → ℝ) : G.form r t x y = G.form r t y x := by
  rw [form,form,G.swap_adj x y, show dot x y = dot y x by simp [dot,mul_comm]]

theorem form_scale (r t c : ℝ) (x y z : V × D → ℝ) :
    G.form r t (fun i => c*x i - y i) z = c*G.form r t x z - G.form r t y z := by
  simp only [form,dot,sub_mul,sum_sub_distrib, mul_assoc,← mul_sum]
  ring

def test (r t : ℝ) (x : V × D → ℝ) (i : V × D) := r*x i + t*G.swap x i

theorem resolvent (r t : ℝ) (x y : V × D → ℝ) :
    G.form r t y (G.test r t x) = (r^2-t^2) * dot y x := by
  simp only [form,dot,test,swap,G.undo _,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem form_bound {r t c : ℝ} (h : |t| ≤ r) (hc : 0 < c) (x y : V × D → ℝ)
    (proj : dot y x = size x) (bd : dot (G.test r t x) x ≤ c*size x) :
    (r^2-t^2)*size x ≤ c * G.form r t y y := by
  let z := G.test r t x
  have a := G.form_pos h (fun i => c*y i - z i)
  rw [form_scale, form_sym, form_scale, G.form_sym r t z (fun i => c*y i - z i), form_scale, G.form_sym r t z y] at a
  unfold z at a
  rw [resolvent,resolvent,proj] at a
  have hn : 0 ≤ r^2-t^2 := sub_nonneg.mpr (sq_le_sq.mpr (h.trans (le_abs_self _)))
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_left bd hn]

theorem signed_estimate {a b r t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht : |t| = b^2) (hr : b^2 ≤ r) (poly : (1-b^2)*a*r + b^2 ≤ r^2)
    (x y : V × D → ℝ) (proj : dot y x = size x) (bd : |dot x (G.swap x)| ≤ a*size x)
    (N : ℝ) (en : size y ≤ b^2*N+(1-b^2)*size x) :
    t*dot y (G.swap y) ≤ b^2*(r*N) := by
  have rp := lt_of_lt_of_le (sq_pos_of_pos hb) hr
  let c := r + b^2*a
  have cp : 0 < c := by dsimp [c]; positivity
  have d : dot (G.test r t x) x ≤ c*size x := by
    have e : dot (G.test r t x) x = r*size x + t*dot x (G.swap x) := by
      simp only [dot,test,add_mul,sum_add_distrib,size,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [e]
    have s := (le_abs_self (t*dot x (G.swap x)))
    rw [abs_mul,ht] at s
    unfold c
    linarith [mul_le_mul_of_nonneg_left bd (sq_nonneg b)]
  have f := G.form_bound (ht.le.trans hr) cp x y proj d
  rw [form,self,← sq_abs t,ht] at f
  apply le_of_mul_le_mul_left _ cp
  have p : c*(r*(1-b^2)) ≤ r^2-(b^2)^2 := by
    unfold c
    linarith [mul_le_mul_of_nonneg_left poly (sq_nonneg b)]
  linarith [mul_le_mul_of_nonneg_right p (size_nn x),
    mul_le_mul_of_nonneg_left en (show 0 ≤ c*r by positivity)]

end Rotation
end ExpandersDiscrepancyAndTucker.Walk
