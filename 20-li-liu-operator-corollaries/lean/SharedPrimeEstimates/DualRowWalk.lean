module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace SharedPrimeEstimates

/-- The congruence used to count denominators through a fixed edge. -/
theorem common_edge_mod {s t q r h k u v J : ℤ}
    (ha : s*h-t*k=q*J) (hb : s*u-t*v=r*J)
    (cop : ∃ x y : ℤ, x*s+y*t=1) : t ∣ h*r-u*q := by
  obtain ⟨x,y,hxy⟩ := cop
  have cross : s*(h*r-u*q)=t*(k*r-v*q) := by
    calc
      _ = (s*h-t*k)*r-(s*u-t*v)*q+t*(k*r-v*q) := by ring
      _ = _ := by rw [ha,hb]; ring
  refine ⟨x*(k*r-v*q)+y*(h*r-u*q),?_⟩
  calc
    _ = (x*s+y*t)*(h*r-u*q) := by rw [hxy,one_mul]
    _ = x*(s*(h*r-u*q))+y*t*(h*r-u*q) := by ring
    _ = _ := by rw [cross]; ring

/-- The two row equations before and after rotation. -/
theorem rotate_pair {q s t a b x y z i j : ℤ}
    (h : s*x-t*y=q*i) (k : a*x-b*z=q*j) :
    a*t*y-s*b*z=q*(s*j-a*i) := by
  calc
    _ = s*(a*x-b*z)-a*(s*x-t*y) := by ring
    _ = _ := by rw [h,k]; ring

/-- A degree slice and a rectangular bound imply a second moment bound. -/
theorem row_slice {ι : Type} (s : Finset ι) (d : ι → ℝ) {L R : ℝ}
    (hl : 0 < L) (lo : ∀ i ∈ s, L ≤ d i) (hi : ∀ i ∈ s, d i ≤ 2*L)
    (rect : (∑ i ∈ s, d i)^2 ≤ R*(s.card : ℝ)) :
    ∑ i ∈ s, (d i)^2 ≤ 4*R ∨ s.card=0 := by
  by_cases h : s.card=0
  · exact Or.inr h
  left
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have low : (s.card : ℝ)*L ≤ ∑ i ∈ s, d i := by
    simpa using (Finset.sum_le_sum lo)
  have low2 := pow_le_pow_left₀ (mul_pos hc hl).le low 2
  have bound : (s.card : ℝ)*L^2 ≤ R := by
    apply le_of_mul_le_mul_right _ hc
    calc
      _ = ((s.card : ℝ)*L)^2 := by ring
      _ ≤ _ := low2.trans rect
  calc
    _ ≤ ∑ _i ∈ s, (2*L)^2 :=
      Finset.sum_le_sum fun i hi' =>
        pow_le_pow_left₀ (hl.le.trans (lo i hi')) (hi i hi') 2
    _ = 4*((s.card : ℝ)*L^2) := by simp; ring
    _ ≤ _ := by linarith

/-- Pair at a centre, then interchange the centres and endpoints. -/
theorem rotated_degree {d ell b z w rho : ℝ}
    (edge : d ≤ rho+ell)
    (rot : d+ell+(4*b-z) ≤ rho+2*b+(4*b-w)) :
    2*d ≤ 2*rho+2*b+z-w := by linarith

theorem rotating_ray {A b w z H rho d : ℝ}
    (deg : 2*b-H ≤ d) (upper : w ≤ z)
    (repeatCost : rho=2*w-A-b)
    (pair : 2*d ≤ 2*rho+2*b+z-w) :
    2*b-H-2*z+A ≤ 0 := by linarith

theorem singly_reduced {A b z H w d : ℝ} (deg : 2*b-H ≤ d)
    (up : w ≤ z) (unique : d ≤ b+max (2*w-A-b) 0)
    (margin : 2*b-H-2*z+A > 0) (thin : H < b) : False := by
  rcases max_choice (2*w-A-b) (0 : ℝ) with h|h <;> rw [h] at unique <;> linarith

theorem reduced_height {A b z H : ℝ} (nn : 0 ≤ H)
    (strong : 0 < 2*b-H-2*z+A) : 2*(z-b) < A := by linarith

theorem two_reductions {g A b z H j k : ℝ} (order : j ≤ k)
    (both : 2*b ≤ j+k) (line : 2*H < g) (area : 2*H+2*z-A < g+2*b) :
    2*H+max j (2*z-A-j) < g+k := by
  rcases max_choice j (2*z-A-j) with h|h <;> rw [h] <;> linarith

#print axioms common_edge_mod
#print axioms rotate_pair
#print axioms row_slice
#print axioms rotated_degree
#print axioms rotating_ray
#print axioms singly_reduced
#print axioms reduced_height
#print axioms two_reductions

end SharedPrimeEstimates
