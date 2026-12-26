module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace DilationWindows

/-- Two points on one primitive recurrence line. -/
theorem line_residue (a b d h m n : ℤ) (ha : a = m*d) (hb : b = n*d) :
    a*(n*h) = b*(m*h) := by rw [ha,hb]; ring

/-- In a thin box, all the differences have zero determinant. -/
theorem thin_determinant {j k u v : ℤ} (h : -1 < j*v-k*u) (hh : j*v-k*u < 1) :
    j*v = k*u := by omega

theorem slope_shear (a b f g p q : ℝ) :
    a*(b*f-q)-b*(a*f-p) = b*p-a*q ∧
    a*(b*f-g)-b*(a*f-g) = (b-a)*g := by constructor <;> ring

/-- The two-column equation after removing the gcd of the column indices. -/
theorem columns (a d b c f g t j l : ℝ) :
    c*(d*b*f-a*g-j)-b*(d*c*f-a*t-l) =
      -(a*(c*g-b*t)+(c*j-b*l)) := by ring

/-- The same inverse works for every common row of these columns. -/
theorem recover_integer {a b c j l t k i z : ℤ}
    (bez : i*c+z*b=1) (eqn : t*(c*j-b*l) + a*k = 0) :
    t*j+a*k*i = b*(z*t*j+i*t*l) := by
  calc
    _ = (i*c+z*b)*(t*j)+a*k*i := by rw [bez, one_mul]
    _ = b*(z*t*j+i*t*l)+i*(t*(c*j-b*l)+a*k) := by ring
    _ = _ := by rw [eqn, mul_zero, add_zero]

theorem recover_real {a d b f g j t k i v : ℝ}
    (hb : b ≠ 0) (eqn : t*j+a*k*i=b*v) :
    t*d*f-a*((t*g-k*i)/b)-v = t*(d*b*f-a*g-j)/b := by
  apply mul_right_cancel₀ hb
  rw [sub_mul, sub_mul, mul_assoc a, div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb]
  rw [mul_comm v b, ← eqn]; ring

/-- This operation removes the slope without changing any of the remaining edges. -/
theorem recenter (a b q f g t : ℝ) :
    b*(q*f-a*t)-a*(q*g-b*t) = q*(b*f-a*g) := by ring

theorem anchor_step (a b h f g t j k : ℝ) :
    (b+h)*f-a*t-k-(b*f-a*g-j) = h*f-a*(t-g)-(k-j) := by ring

theorem divided_slope {h a f t d : ℝ} (hd : d ≠ 0) (hh : h ≠ 0) :
    d*h*(f-a*(t/(d*h))) = d*(h*f)-a*t := by
  rw [mul_sub, mul_left_comm _ a, mul_div_cancel₀ _ (mul_ne_zero hd hh)]
  ring

theorem chain (a m f g h j k q t : ℝ) :
    (a*m)*f-(t*q)*h-(m*j+t*k) =
    m*(a*f-t*g-j)+t*(m*g-q*h-k) := by ring

theorem sum_squares {ι : Type} (s : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ s, d i)^2 ≤ (s.card : ℝ)*(∑ i ∈ s, (d i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) d
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem multiplicity_energy {ι : Type} (s : Finset ι) (r v : ι → ℝ) (K : ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (up : ∀ i ∈ s, r i ≤ K) :
    (∑ i ∈ s, r i*v i)^2 ≤ (∑ i ∈ s, r i)*K*(∑ i ∈ s, v i^2) := by
  have h : ∑ i ∈ s, (r i)^2 ≤ (∑ i ∈ s, r i)*K := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (up i hi) (hr i hi)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s r v).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms line_residue
#print axioms thin_determinant
#print axioms slope_shear
#print axioms columns
#print axioms recover_integer
#print axioms recover_real
#print axioms recenter
#print axioms anchor_step
#print axioms divided_slope
#print axioms chain
#print axioms sum_squares
#print axioms multiplicity_energy

end DilationWindows
