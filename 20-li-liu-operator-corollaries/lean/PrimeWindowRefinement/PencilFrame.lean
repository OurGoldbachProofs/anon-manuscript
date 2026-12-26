module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace PrimeWindowRefinement

/-- The third coordinate along a lattice progression is a fixed linear
combination of its first two coordinates, even off the integer progression. -/
theorem pencil_cofactor (a b c h k l i : ℝ) :
    (h*b-k*a)*(c+i*l) = (l*b-k*c)*(a+i*h)+(h*c-l*a)*(b+i*k) := by ring

theorem pencil_resolve {a b c h k l : ℝ} (det : h*b-k*a ≠ 0) :
    ∃ C D : ℝ, ∀ i : ℝ, c+i*l = C*(a+i*h)+D*(b+i*k) := by
  refine ⟨(l*b-k*c)/(h*b-k*a), (h*c-l*a)/(h*b-k*a), ?_⟩
  intro i
  apply mul_left_cancel₀ det
  conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc (h*b-k*a), mul_div_cancel₀ _ det,
    mul_div_cancel₀ _ det]
  exact pencil_cofactor a b c h k l i

theorem common_modulation {a b c C D : ℝ} (hc : c=C*a+D*b) (K r u v : ℝ) :
    r*(a*u-b*v+K*c) = (a*r)*(u+K*C)-(b*r)*(v-K*D) := by rw [hc]; ring

theorem rescale_frequency {a b v : ℝ} (hb : b ≠ 0) :
    (a/b)*(b*v) = a*v := by rw [← mul_assoc, div_mul_cancel₀ _ hb]

theorem shear_det {a b h k : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2)
    (hb : 1 ≤ b) (hh : 1 ≤ h) (hk : k ≤ 1/8) :
    3/4 ≤ h*b-k*a := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hk) ha]

theorem ratio_variation (a b h k i j : ℝ) :
    (a+i*h)*(b+j*k)-(a+j*h)*(b+i*k) = (i-j)*(h*b-k*a) := by ring

theorem line_parameter {b c k l : ℝ}
    (u : 0 < b) (v : 0 < b+k)
    (w : c*(b+k) < (c+l)*b) : c/b < (c+l)/(b+k) :=
  (div_lt_div_iff₀ u v).mpr w

/-- A finite moment bound for the paired Mellin amplitudes. -/
theorem paired_modes {ι : Type} (s : Finset ι) (A B W : ι → ℝ) (K : ℝ)
    (cap : ∀ j ∈ s, |W j| ≤ K) :
    (∑ j ∈ s, |A j * B j * W j|)^2 ≤
      (∑ j ∈ s, A j ^ 2) * ((∑ j ∈ s, B j ^ 2) * K^2) := by
  have aux := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => |A j|) (fun j => |B j * W j|)
  simp only [← abs_mul, sq_abs, mul_pow] at aux
  apply le_trans (by simpa only [mul_assoc, mul_pow] using aux :
    (∑ j ∈ s, |A j * B j * W j|)^2 ≤ (∑ j ∈ s, A j ^ 2) *
      (∑ j ∈ s, B j ^ 2 * W j ^ 2))
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap j hj) 2

theorem dyadic_mesh {u : ℝ} (lo : 3/100 ≤ u) (hi : u ≤ 271/1000) :
    1/100 < 3/40-2*u/9 ∧ 6/1000 < u/3-3/1000 ∧ u/3 < 1/10 := by
  constructor
  · linarith
  · constructor <;> linarith

/-- Three normalized differences followed by the second derivative estimate. -/
theorem difference_saving {u v pow a b c : ℝ}
    (lo : 3/100 ≤ u) (hi : u ≤ 271/1000)
    (vl : u/3-3/1000 ≤ v) (vh : v ≤ u/3)
    (dd : pow ≤ max (-v/2) (v/2-3/40))
    (da : 2*a ≤ max (-1/1000) pow)
    (db : 2*b ≤ max (-1/1000) a)
    (dc : 2*c ≤ max (-1/1000) b) : c ≤ -1/8000 := by
  have hp : pow ≤ -1/1000 := by rcases le_max_iff.mp dd with h|h <;> linarith
  have ha : a ≤ -1/2000 := by rw [max_eq_left hp] at da; linarith
  have hb : b ≤ -1/4000 := by rcases le_max_iff.mp db with h|h <;> linarith
  rcases le_max_iff.mp dc with h|h <;> linarith

theorem modulation_budget {d t : ℝ} (h : t ≥ 2/9) (dense : t-d ≤ 3/100000) :
    3*(3/100) < d-1/8000 := by
  linarith

#print axioms pencil_cofactor
#print axioms pencil_resolve
#print axioms common_modulation
#print axioms rescale_frequency
#print axioms shear_det
#print axioms ratio_variation
#print axioms line_parameter
#print axioms paired_modes
#print axioms dyadic_mesh
#print axioms difference_saving
#print axioms modulation_budget

end PrimeWindowRefinement
