module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace PrimeDilation

/-- Retain the diagonal when estimating the number of occupied image cells. -/
theorem occupancy {ι : Type*} (s : Finset ι) (m : ι → ℝ) {C : ℝ}
    (pairs : ∑ i ∈ s, m i * (m i - 1) ≤ C) :
    (∑ i ∈ s, m i)^2 ≤ (s.card : ℝ) * ((∑ i ∈ s, m i) + C) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) m
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hp : ∑ i ∈ s, m i ^ 2 ≤ (∑ i ∈ s, m i) + C := by
    simp_rw [mul_sub, mul_one, ← sq] at pairs
    rw [Finset.sum_sub_distrib] at pairs
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))

/-- Equality of two projected residues forces a divisibility for their labels. -/
theorem two_ratios {p t s l h k q j f i b : ℤ} (inv : i*h+b*q=1)
    (one : p*h-t*k=q*j) (two : s*h-l*k=q*f) :
    q ∣ p*l-s*t := by
  refine ⟨i*(l*j-t*f)+b*(p*l-s*t), ?_⟩
  calc
    _ = (i*h+b*q)*(p*l-s*t) := by rw [inv, one_mul]
    _ = i*(l*(p*h-t*k)-t*(s*h-l*k))+q*b*(p*l-s*t) := by ring
    _ = _ := by rw [one,two]; ring

theorem small_multiple {q d : ℤ} (dvd : q ∣ d) (lo : -q < d) (hi : d < q) :
    d = 0 := by
  obtain ⟨m, rfl⟩ := dvd
  have hq : 0 < q := by linarith
  rcases lt_trichotomy m 0 with h|h|h
  · have hm : m ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left hm hq.le]
  · rw [h,mul_zero]
  · have hm : 1 ≤ m := by omega
    linarith [mul_le_mul_of_nonneg_left hm hq.le]

theorem shear (u v j s t k x y : ℝ) :
    (u*t-s*v)*x - (j*t-k*v) = t*(u*x-v*y-j)-v*(s*x-t*y-k) ∧
    (u*t-s*v)*y - (s*j-u*k) = s*(u*x-v*y-j)-u*(s*x-t*y-k) := by
  constructor <;> ring

theorem three_rows (a b c d e f g h i x y : ℝ) :
    (a*e-d*b)*i+(d*h-g*e)*c+(g*b-a*h)*f =
    (a*e-d*b)*(i-g*x+h*y)+(d*h-g*e)*(c-a*x+b*y)+(g*b-a*h)*(f-d*x+e*y) := by
  ring

/-- First projection of the simultaneous lift, including its integer discrepancy. -/
theorem projected_error (q h p k : ℤ) (x y : ℝ) :
    (q:ℝ)*y - ((p*h-q*k : ℤ):ℝ) =
    p*((q:ℝ)*x-h) + q*(y-p*x+k) := by
  push_cast
  ring

/-- Elimination at the two endpoints of a path. -/
theorem two_steps (s t l f x y z j k : ℝ) :
    (s*l)*x-(t*f)*z-(l*j+t*k)=l*(s*x-t*y-j)+t*(l*y-f*z-k) := by ring

#print axioms occupancy
#print axioms two_ratios
#print axioms small_multiple
#print axioms shear
#print axioms three_rows
#print axioms projected_error
#print axioms two_steps
end PrimeDilation
