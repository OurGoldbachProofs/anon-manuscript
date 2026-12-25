import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinQuadraticOpt

/-- Eliminate one of the two angles using two short rows. -/
theorem cramer (x y a b c d m n : ℝ) :
    (a*d-b*c)*x-(d*m-b*n) = d*(a*x-b*y-m)-b*(c*x-d*y-n) ∧
    (a*d-b*c)*y-(c*m-a*n) = c*(a*x-b*y-m)-a*(c*x-d*y-n) := by
  constructor <;> ring

/-- If approximate vanishing forces exact vanishing, retain the congruence. -/
theorem recover (D A C u v b q m : ℤ)
    (h : |((q*b*(u*A-v*C) - D*m : ℤ) : ℝ)| < 1) :
    D ∣ q*b*(u*A-v*C) := by
  have hz : |q*b*(u*A-v*C) - D*m| < (1:ℤ) := by exact_mod_cast h
  exact ⟨m,sub_eq_zero.mp (by rw [abs_lt] at hz; lia)⟩

/-- Intersect a congruence lattice with a thin strip, then take a geometric mean. -/
theorem rank_two (W P H A B Z : ℝ)
    (hh : 0 ≤ H) (ha : Z ≤ A) (hb : Z ≤ B)
    (hz : 0 ≤ Z) (hg : A*B*H ≤ W^4*P) :
    Z^2*H ≤ W^4*P := by
  rw [sq]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul ha hb hz (hz.trans ha)) hh) hg

/-- Exponent comparison at a popular slope. -/
theorem rank_one (r p u b g h : ℚ)
    (hr : 67/1000 ≤ r) (hp : 0 ≤ p)
    (hu : 2*r-72/1000+p/2 ≤ r-u)
    (hb : 2*r-72/1000+p/2 ≤ b)
    (hg : 2*r-72/1000+p/2 ≤ r-g/2)
    (hh : h ≤ p+u+r-b) (hn : 0 ≤ u) :
    p ≤ 1/100 ∧ u ≤ 5/1000 ∧ g+p ≤ 1/100 ∧ h ≤ 1/100 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A narrow interval for each primitive centre, with bounded overlap loss. -/
theorem sparse_neighbours (p q h : ℚ)
    (ha : p ≤ 5/1000) (hb : q ≤ 1/100) (hc : h ≤ 1/100) :
    2*p + 2*q + h ≤ 1/25 := by linarith

theorem free_and_ordinary (s : ℚ) (hs : s = 9/250) :
    (1/2 + (67/1000)/2 : ℚ) < 3/4-6*s ∧
    2*(2*s) < 1/2-4*s ∧ 1/3 < 1/2-4*s ∧ 4*s < 4/25 ∧
    6*(2*s)+3*(4*s) < 1 := by
  subst s
  norm_num

theorem fourth_moment (s : ℚ) (hs : s = 9/250) :
    (1/25-1-4/28 : ℚ) < -1-2*s ∧ 1-2*s < 13/14 := by
  subst s
  norm_num

/-- A square-root gain for progressions at the real and finite places. -/
theorem poisson_budget (r s q : ℚ) (h : r ≤ 1-3*s) :
    1/2+r/2+q/2+(s-q)/2 ≤ 1-s := by linarith

/-- A four-slot obstruction to picking one of the two estimates. -/
theorem quarter_obstruction (s : ℚ) (hs : 1/8 < s) :
    1/4 < 2*s ∧ 1-4*s < 1/2 ∧ 1-3*s < 3/4 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The contribution of a growing moment after freezing the smooth part. -/
theorem rough_saving (r t : ℚ) (hr : r ≤ 1/100) (ht : 1/2-r ≤ t) :
    1+1/100+2/100- (1-8/100)*t < 11/16 := by linarith

/-- An integral sum of reduced fractions cannot have a prime in a single
denominator. The hypothesis uses a common denominator and signed numerators. -/
theorem repeated_prime {ι : Type*} [DecidableEq ι] (s : Finset ι) (a q : ι → ℤ)
    (p : ℤ) (hp : Prime p) (i : ι) (hi : i ∈ s) (hq : p ∣ q i) (ha : ¬p ∣ a i)
    (hz : (∏ k ∈ s, q k) ∣ ∑ j ∈ s, a j * ∏ k ∈ s.erase j, q k) :
    ∃ j ∈ s, j ≠ i ∧ p ∣ q j := by
  have h := dvd_trans (dvd_trans hq (Finset.dvd_prod_of_mem q hi)) hz
  rw [← s.add_sum_erase (fun j => a j * ∏ k ∈ s.erase j, q k) hi] at h
  have hrest : p ∣ ∑ j ∈ s.erase i, a j * ∏ k ∈ s.erase j, q k := by
    apply Finset.dvd_sum
    intro j hj
    have ht : i ∈ s.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩
    exact dvd_mul_of_dvd_right (dvd_trans hq (Finset.dvd_prod_of_mem q ht)) _
  have hfactor := (hp.dvd_or_dvd ((dvd_add_left hrest).mp h)).resolve_left ha
  obtain ⟨j,hj,hdiv⟩ := (hp.dvd_finsetProd_iff q).mp hfactor
  exact ⟨j,(Finset.mem_erase.mp hj).2,(Finset.mem_erase.mp hj).1,hdiv⟩

/-- A uniform estimate is needed even on the close pairs. -/
theorem packing (R C M E U V : ℝ)
    (hr : 0 < R) (hv : V + C ≤ U)
    (h : R^2 * U ≤ R^2 * V + R * M * E) :
    R * C ≤ M * E := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg R)]

end ThinQuadraticOpt
#print axioms ThinQuadraticOpt.cramer
#print axioms ThinQuadraticOpt.recover
#print axioms ThinQuadraticOpt.rank_two
#print axioms ThinQuadraticOpt.rank_one
#print axioms ThinQuadraticOpt.sparse_neighbours
#print axioms ThinQuadraticOpt.free_and_ordinary
#print axioms ThinQuadraticOpt.fourth_moment
#print axioms ThinQuadraticOpt.poisson_budget
#print axioms ThinQuadraticOpt.quarter_obstruction
#print axioms ThinQuadraticOpt.rough_saving
#print axioms ThinQuadraticOpt.repeated_prime
#print axioms ThinQuadraticOpt.packing
