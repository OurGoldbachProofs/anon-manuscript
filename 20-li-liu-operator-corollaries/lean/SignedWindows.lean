import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SignedWindows

/-- A restricted second moment may depend on the number of selected targets. -/
theorem restrictedCount {ι : Type} (B : Finset ι) (f : ι → ℝ) (t a b : ℝ)
    (ht : 0 < t) (h : ∀ i ∈ B, t ≤ |f i|)
    (budget : ∑ i ∈ B, (f i)^2 ≤ a + B.card*b) (gap : b ≤ t^2/2) :
    (B.card : ℝ)*t^2 ≤ 2*a := by
  have lower : (B.card : ℝ)*t^2 ≤ ∑ i ∈ B, (f i)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa using pow_le_pow_left₀ ht.le (h i hi) 2
  linarith only [lower, budget, mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) B.card)]

theorem signedCost (c x y z : ℝ) (hp : (x-c)^2 ≤ y) (hm : (z-c)^2 ≤ y) :
    (x-z)^2 ≤ 4*y := by
  nlinarith only [hp,hm,sq_nonneg (x+z-2*c)]

theorem scaleExponents (loss : ℚ) (h : loss < 1/10) :
    7/3-2*(1-loss)=1/3+2*loss ∧ 9/5-2*(1-loss)<0 := by
  constructor <;> linarith

theorem coarsening (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3/8-u-v ≤ 2-max (5/8) (min (2/3) (3/5 + max u v / 2))-1 := by
  have hm : max u v ≤ u+v := max_le (by linarith) (by linarith)
  have hb : max (5/8) (min (2/3) (3/5 + max u v / 2)) ≤ 5/8 + u+v :=
    max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
  linarith

/-- The use of a fixed prime in the column requires no prime powers. -/
theorem twoObstructions (p : ℕ) (h : p % 35 = 29) :
    5 ∣ p+6 ∧ 7 ∣ p+6 := by omega

theorem fixedShift (p q t : ℕ) (e : t ∣ p+q) :
    t*((p+q)/t)=p+q ∧ t*((p+q)/t)+q=p+2*q := by
  rw [Nat.mul_div_cancel' e]
  omega

theorem splitProduct {p q t N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : p ∣ t) (sum : p+q=t*N) : p=q := by
  have e : p ∣ p+q := sum.symm ▸ dvd_mul_of_dvd_left ht N
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ((Nat.dvd_add_right (dvd_refl p)).mp e)

theorem shiftProduct {p q t N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : p ∣ t) (diff : q=p+t*N) : p=q := by
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  rw [diff]
  exact dvd_add (dvd_refl p) (dvd_mul_of_dvd_left ht N)

/-- A fixed compensated channel has a sharp envelope at the two endpoint densities. -/
theorem boxBound (s x : ℝ) (hx : 0 ≤ x) (h : x ≤ 4*s) : |s-x| ≤ 3*s := by
  rw [abs_le]
  constructor <;> linarith

theorem worstEndpoint (s : ℝ) (hs : 0 ≤ s) : |s-4*s|=3*s := by
  rw [abs_of_nonpos (by linarith)]
  ring

theorem centralObstruction (S c Q C : ℝ) (hs : 0 < S) (hq : 0 < Q)
    (envelope : ∀ g : ℝ, 0 ≤ g → g ≤ 4*S → |S-g| * c ≤ C*S*Q) :
    3*(c/Q) ≤ C := by
  have x := envelope (4*S) (by positivity) le_rfl
  rw [worstEndpoint _ hs.le] at x
  rw [← mul_div_assoc, div_le_iff₀ hq]
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [x]

theorem columnEquivalence (a b t u v E : ℝ)
    (up : t ≤ a+u+E) (down : a ≤ t+E) (cap : u ≤ a) (hb : b ≤ v) :
    t+b ≤ 2*a+E+v ∧ a ≤ t+E := by
  exact ⟨by linarith,down⟩

end SignedWindows

#print axioms SignedWindows.restrictedCount
#print axioms SignedWindows.signedCost
#print axioms SignedWindows.scaleExponents
#print axioms SignedWindows.coarsening
#print axioms SignedWindows.twoObstructions
#print axioms SignedWindows.fixedShift
#print axioms SignedWindows.splitProduct
#print axioms SignedWindows.shiftProduct
#print axioms SignedWindows.boxBound
#print axioms SignedWindows.worstEndpoint
#print axioms SignedWindows.centralObstruction
#print axioms SignedWindows.columnEquivalence
