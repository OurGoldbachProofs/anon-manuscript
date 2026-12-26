module
public import WindowNormals

@[expose] public section
namespace CoupledArcBounds

/-- A single integral equation for the lift of a labelled edge. -/
theorem row_cross {a b j q h k r p s : ℤ}
    (one : a*h-b*k=q*j) (two : a*p-b*s=r*j) :
    a*(h*r-p*q)=b*(k*r-s*q) := by
  calc
    _ = (a*h-b*k)*r-(a*p-b*s)*q+b*(k*r-s*q) := by ring
    _ = _ := by rw [one,two]; ring

theorem line_divisor {a b j q h k r p s : ℤ}
    (one : a*h-b*k=q*j) (two : a*p-b*s=r*j)
    (cop : ∃ x y : ℤ, x*a+y*b=1) :
    b ∣ h*r-p*q := by
  obtain ⟨x,y,hxy⟩ := cop
  refine ⟨x*(k*r-s*q)+y*(h*r-p*q),?_⟩
  calc
    _ = (x*a+y*b)*(h*r-p*q) := by rw [hxy,one_mul]
    _ = x*(a*(h*r-p*q))+y*b*(h*r-p*q) := by ring
    _ = _ := by rw [row_cross one two]; ring

theorem unique_direction {b h k q r : ℤ} (hb : b>0)
    (dvd : b ∣ h*r-k*q) (hl : -b < h*r-k*q) (hu : h*r-k*q < b) :
    h*r=k*q := by
  obtain ⟨m,hm⟩ := dvd
  have low : -1 < m := by
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [mul_neg_one, ← hm]
    exact hl
  have high : m < 1 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [mul_one, ← hm]
    exact hu
  have zero : m=0 := by omega
  rw [zero,mul_zero] at hm
  exact sub_eq_zero.mp hm

/-- Outgoing edges at one vertex, counted separately in each direction. -/
theorem outgoing_pairs {ι : Type} (s : Finset ι) (d : ι → ℝ) {B : ℝ}
    (cap : ∀ i ∈ s, d i ≤ B) (nn : ∀ i ∈ s, 0 ≤ d i) :
    ∑ i ∈ s, (d i)^2 ≤ B * ∑ i ∈ s, d i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (cap i hi) (nn i hi)

theorem outgoing_gap {b H d v : ℝ} (deg : 2*b-H ≤ d)
    (cheap : H < b) : v+d+b < v+2*d := by linarith

theorem primitive_or_removed {A z b H g w j k : ℝ}
    (jpos : 0 ≤ j) (order : j ≤ k) (some : b ≤ k)
    (choice : w ≤ max j (2*z-A-j))
    (area : 2*H+2*z-A < g+b)
    (line : 2*H < g) :
    2*H+w < g+k := by
  rcases max_choice j (2*z-A-j) with a|a <;> rw [a] at choice <;> linarith

theorem high_ray_test {A z b H g w : ℝ}
    (above : A+b ≤ 2*w) (upper : w ≤ z)
    (gap : 2*H+4*z-2*A-2*b < g) :
    2*H+z-w+2*max (2*w-A-b) 0 < g := by
  rw [max_eq_left (by linarith : 0 ≤ 2*w-A-b)]
  linarith

theorem triple_phase (a b c d e f x y z w i j k : ℝ) :
    a*c*e*x-b*d*f*w-(c*e*i+b*e*j+b*d*k) =
      c*e*(a*x-b*y-i)+b*e*(c*y-d*z-j)+b*d*(e*z-f*w-k) := by ring

theorem endpoint_shortage {A H g z v b r : ℝ}
    (req : v+3*(2*b-H) ≤ v+max (2*z-A) (z-g)+(z-g)+r)
    (pair : r = 6*b-z)
    (area : 3*H+2*z-A < g) (line : 3*H+z-g < g) : False := by
  rcases max_choice (2*z-A) (z-g) with h|h <;> rw [h] at req <;> linarith

#print axioms row_cross
#print axioms line_divisor
#print axioms unique_direction
#print axioms outgoing_pairs
#print axioms outgoing_gap
#print axioms primitive_or_removed
#print axioms high_ray_test
#print axioms triple_phase
#print axioms endpoint_shortage

end CoupledArcBounds
