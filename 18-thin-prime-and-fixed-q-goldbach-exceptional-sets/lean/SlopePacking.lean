import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SlopePacking

/-- Combine the norm congruence and the dot-product congruence.
The coefficients p,q have a fixed Bezout combination c. -/
theorem determinant_dvd {r s u v k d p q a b c : ℤ}
    (line : k ∣ r*v - s*u) (l : d ∣ p*r + q*s) (m : d ∣ p*u + q*v)
    (bez : a*p + b*q = c) :
    lcm k d ∣ c*(r*v - s*u) := by
  apply lcm_dvd
  · exact dvd_mul_of_dvd_right line _
  rw [← bez, show (a*p+b*q)*(r*v-s*u) =
    (a*v-b*u)*(p*r+q*s) + (b*r-a*s)*(p*u+q*v) by ring]
  exact dvd_add (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right m _)

/-- A common primitive residue direction forces the first divisibility. -/
theorem projective_line {r s u v k t : ℤ}
    (h₁ : k ∣ s-t*r) (h₂ : k ∣ v-t*u) : k ∣ r*v-s*u := by
  rw [show r*v-s*u = r*(v-t*u)-u*(s-t*r) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

theorem sector_cost {a m p b r j k w n : ℝ}
    (width : w ≤ p+r+m-b+j+k)
    (mult : k+m ≤ a-p/2)
    (angular : n ≤ a-p/2+b-r-j)
    (fiber : r-a+p/2 ≤ b-j) :
    max (a-p/2-m-k) n + w ≤ 2*a := by
  rcases le_total (a-p/2-m-k) n with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem width_from_counts {a m p b r j k w : ℝ}
    (width : w ≤ p+r+m-b+j+k)
    (fiber₁ : r-a+p/2 ≤ b-j)
    (fiber₂ : r-a+p/2 ≤ r-m-k) :
    w ≤ 2*a := by linarith

/-- The denominator at a vertex is reduced separately from its coefficient. -/
theorem root_count {a b p q g j t : ℕ} (hp : p = g*t) (hq : q = j*t)
    (ht : 0 < t) (ord : q ≤ p) (ha : g ∣ a) (hb : j ∣ b) :
    j ≤ g ∧ ∃ u v, a = g*u ∧ b = j*v ∧ u*j ≤ a := by
  rw [hp, hq] at ord
  have hj := Nat.le_of_mul_le_mul_right ord ht
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨hj, u, v, hu, hv, by rw [hu, mul_comm u]; exact Nat.mul_le_mul_right _ hj⟩

theorem fractions_unique {a b q t : ℤ} (hz : |a*t-b*q| < 1) :
    a*t = b*q := by
  rw [abs_lt] at hz
  omega

end SlopePacking

#print axioms SlopePacking.determinant_dvd
#print axioms SlopePacking.projective_line
#print axioms SlopePacking.sector_cost
#print axioms SlopePacking.width_from_counts
#print axioms SlopePacking.root_count
#print axioms SlopePacking.fractions_unique
