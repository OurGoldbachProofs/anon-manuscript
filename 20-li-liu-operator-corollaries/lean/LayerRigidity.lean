import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LayerRigidity

noncomputable def budget (u w d s e p x y : ℝ) : ℝ :=
  -4/5 + 6*u + 10*s - 8*e - 11*p - 3*x - 2*y + 5*w/2 - 2*d

theorem narrowBand (u w d s e p x y t : ℝ)
    (hw : 0 ≤ w+t) (hd : -4*w-t ≤ 3*d) (hu : u+w ≤ 1/20+t)
    (hs : s ≤ u+t) (he : -t ≤ e) (hp : -t ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : -t ≤ budget u w d s e p x y) :
    x+y ≤ 29*t ∧ u-s ≤ 6*t ∧ w ≤ 5*t := by
  unfold budget at hr
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem deficiency (n p v : ℝ) :
    n + 2*p + max (v-n-2*p) 0 - max (n+2*p-v) 0 = v := by
  rcases le_total v (n+2*p) with h|h
  · rw [max_eq_right (by linarith : v-n-2*p ≤ 0), max_eq_left (by linarith : 0 ≤ n+2*p-v)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ v-n-2*p), max_eq_right (by linarith : n+2*p-v ≤ 0)]
    ring

theorem tightBand (u w d s e p x y t b r : ℝ) (hu : u+w ≤ 1/20+b)
    (hw : t-r ≤ w) (hd : -4*w+4*t-r ≤ 3*d)
    (hs : s ≤ u-2*t+r) (he : 2*t-r ≤ e) (hp : t-r ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    budget u w d s e p x y+t ≤ 16*b-119*t/2+81*r/2 := by
  unfold budget
  linarith

theorem strictGap (t r : ℝ) (ht : 0 < t) (hr : 28*r < t) :
    16*(7*t/2) - 119*t/2 + 81*r/2 + r < 0 := by linarith

theorem endpointBudget (n d e p : ℝ) (hn : 0 < n) (hd : 0 ≤ d)
    (he : n*d ≤ e) (hp : e*d/2 ≤ p) :
    e*d*3/8 ≤ p-n^2*(d^2/(8*n)) := by
  have h : n^2*(d^2/(8*n)) = n*d*d/8 := by field_simp
  rw [h]
  linarith [mul_le_mul_of_nonneg_right he hd]

end LayerRigidity

#print axioms LayerRigidity.narrowBand
#print axioms LayerRigidity.deficiency
#print axioms LayerRigidity.tightBand
#print axioms LayerRigidity.strictGap
#print axioms LayerRigidity.endpointBudget
