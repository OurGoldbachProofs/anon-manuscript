import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SlopePaths

open Finset

theorem wedge_bound {ι : Type} (s : Finset ι) (d : ι → ℝ) (m : ℝ)
    (h : ∑ i ∈ s, d i = s.card * m) :
    (s.card : ℝ) * m ^ 2 ≤ ∑ i ∈ s, (d i) ^ 2 := by
  have hpos : 0 ≤ ∑ i ∈ s, ((d i)^2 - 2*m*d i + m^2) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (d i - m)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h, sum_const, nsmul_eq_mul] at hpos
  nlinarith

theorem compose (A B C E α β γ n k : ℝ) :
    A*C*α - B*E*γ - (C*n + B*k) =
      C*(A*α - B*β - n) + B*(C*β - E*γ - k) := by ring

theorem reduced_width {a m b r p d₁ d₂ d q z : ℝ}
    (h1 : r-a+p/2 ≤ b-d₁) (h2 : r-a+p/2 ≤ r-m-d₂)
    (h3 : d-q ≤ d₁+d₂) (h4 : q ≤ p) (h5 : b ≤ r)
    (hw : z ≤ p+r+m-b+d-q) : m+d ≤ 2*a ∧ z ≤ 2*a := by
  constructor <;> linarith

theorem path_balance {R G J F M H D L : ℝ}
    (left : R+G+J ≤ 2*L+2*M+H+D)
    (right : R+F ≤ 2*L+2*M+H+D)
    (ends : R ≤ 2*L+G+J+F+D-M-H)
    (m : 2*M ≤ D) (h : M+H ≤ D) : 3*R ≤ 6*L+5*D := by
  linarith

theorem fourth_layer {v z r R : ℝ}
    (hv : v ≤ 5/134) (hz : z ≤ 2*v) (hr : 1/2-12*v ≤ r)
    (hc : 3*R ≤ 6*(2*v-z)+10*(z-r) ∨
      R ≤ 2*(2*v-z)+10*(z-r)-17/100) :
    3-4*v+R ≤ 3-10/134 := by
  rcases hc with h | h <;> linarith

end SlopePaths

#print axioms SlopePaths.wedge_bound
#print axioms SlopePaths.compose
#print axioms SlopePaths.reduced_width
#print axioms SlopePaths.path_balance
#print axioms SlopePaths.fourth_layer
