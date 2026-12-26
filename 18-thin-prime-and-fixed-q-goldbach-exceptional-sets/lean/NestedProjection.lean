import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NestedProjection

theorem two_sided {p q u v a b : ℝ}
    (h₁ : a ≤ p) (h₂ : b ≤ q) (h₃ : p ≤ u) (h₄ : q ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : a*v+u*b-u*v ≤ p*q := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄),
    mul_nonneg (sub_nonneg.mpr h₁) (hq.trans h₄),
    mul_nonneg (hp.trans h₃) (sub_nonneg.mpr h₂)]

theorem triple {x y z h : ℝ} (hx : h ≤ x) (hy : h ≤ y)
    (hz : h ≤ z) (ht : x+y+z = 1) (ha : 1-3*h ≠ 0) :
    (x-h)/(1-3*h)+(y-h)/(1-3*h)+(z-h)/(1-3*h) = 1 ∧
    x ≤ 1-2*h ∧ y ≤ 1-2*h ∧ z ≤ 1-2*h := by
  constructor
  · rw [← add_div, ← add_div, div_eq_iff ha]
    linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem recurse {A B G d h a b I r : ℝ}
    (tot : A+B+G = I) (gap : G = a) (wide : d-h ≤ A)
    (lo : a+d < r) (hi : r < I-a-d-b)
    (sep : b+h < a+d) :
    b+(d-A) < r ∧ r < B-b-(d-A) ∧ 2*d ≤ 2*A+2*h := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem square_gain {a g p h : ℝ} (s : 0 ≤ p)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hn : p ≤ h) :
    (a*g)*(a*p) ≤ a^2*g*h ∧ 0 ≤ (a*g)*(a*p) := by
  constructor
  · calc (a*g)*(a*p) = a^2*g*p := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  · positivity

theorem balance {D J h : ℝ} (hh : 0 ≤ h) :
    D - 2*((D+J)/(h+2)) = (h*D-2*J)/(h+2) := by
  have h0 : h+2 ≠ 0 := by linarith
  field_simp
  ring

end NestedProjection

#print axioms NestedProjection.two_sided
#print axioms NestedProjection.triple
#print axioms NestedProjection.recurse
#print axioms NestedProjection.square_gain
#print axioms NestedProjection.balance
