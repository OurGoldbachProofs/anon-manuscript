import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open ArithmeticFunction

def shortDiv (Y n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with d ≤ Y, (moebius d : ℝ) * Real.log (n / d : ℕ)

def longDiv (Y n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with ¬ d ≤ Y, (moebius d : ℝ) * Real.log (n / d : ℕ)

theorem divisor_split (Y n : ℕ) :
    vonMangoldt n = shortDiv Y n + longDiv Y n := by
  unfold shortDiv longDiv
  rw [Finset.sum_filter_add_sum_filter_not, ← moebius_mul_log_eq_vonMangoldt]
  simp only [ArithmeticFunction.mul_apply, intCoe_apply, log_apply]
  rw [Nat.sum_divisorsAntidiagonal fun i j => (moebius i : ℝ) * Real.log j]

def reflected (N : ℕ) (J : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  (∑ n ∈ J, f n * g (N - n)) / N

def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

theorem tail_square (Y N : ℕ) (J : Finset ℕ) :
    reflected N J (longDiv Y) (longDiv Y) =
      reflected N J vonMangoldt vonMangoldt - reflected N J (shortDiv Y) vonMangoldt -
      reflected N J vonMangoldt (shortDiv Y) + reflected N J (shortDiv Y) (shortDiv Y) := by
  unfold reflected
  rw [← sub_div, ← sub_div, ← add_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [divisor_split Y n, divisor_split Y (N - n)]
  ring

theorem tail_prime (Y N : ℕ) (J : Finset ℕ) :
    reflected N J (longDiv Y) primeWeight =
      reflected N J vonMangoldt primeWeight - reflected N J (shortDiv Y) primeWeight := by
  unfold reflected
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [divisor_split Y n]
  ring

def localFactor (B p x y : ℝ) := 1 + (B*p-1)*x*y/((1-x)*(1-y))

theorem factor_recovery (B p x y : ℝ) (hx : x ≠ 1) (hy : y ≠ 1) :
    localFactor B p x y * (1-x) * (1-y) = 1-x-y+B*p*x*y := by
  unfold localFactor
  have h := sub_ne_zero.mpr hx.symm
  have k := sub_ne_zero.mpr hy.symm
  field_simp
  ring

theorem local_specialization {p : ℝ} (hp : 1 < p) :
    localFactor 1 p (1/p) (1/p) = (1-1/p)⁻¹ ∧
    localFactor 0 p (1/p) (1/p) = 1 - 1/(p-1)^2 := by
  have h : 0 < p := by linarith
  have k : 0 < p-1 := by linarith
  have u : 0 < 1-1/p := sub_pos.mpr ((div_lt_one h).mpr hp)
  unfold localFactor
  constructor <;> field_simp <;> ring

def peelRate (b : ℝ) := min (min (1/2-b) (1-2*b)) (b/2)

theorem peeling_optimum (b : ℝ) :
    peelRate b ≤ 1/6 ∧ (peelRate b = 1/6 ↔ b = 1/3) := by
  unfold peelRate
  constructor
  · simp only [min_le_iff]
    by_cases h : b ≤ 1/3
    · right; linarith
    · left; left; linarith
  · constructor
    · intro h
      have k := le_of_eq h.symm
      simp only [le_min_iff] at k
      linarith
    · rintro rfl
      norm_num

theorem centered_support {N y d m : ℕ} (h : N-y = d*m) (hm : 2 ≤ m)
    (hy : N ≤ 3*y) : d ≤ N/3 := by
  have := Nat.mul_le_mul_left d hm
  omega

open Real

/-- The slack on Y permits rounding down. W may include the
logarithmic cost of the discrepancy-to-trace transfer. -/
theorem peeling_power_bound {N Y W C σ δ : ℝ} (hN : 1 ≤ N)
    (hw : 0 ≤ W) (hc : 0 ≤ C) (hd : 0 < δ) (hs : 0 < σ)
    (hs' : 1/2 - δ/2 ≤ σ) (hs'' : σ ≤ 1/2)
    (hy : N ^ (1/3-δ/4) ≤ Y) (hy' : Y ≤ N ^ (1/3 : ℝ))
    (cost : W * (2*C*(log N)^2 + 1 + 3*C) ≤ N^(δ/2)) :
    W * (2*Y*(C*sqrt N*(log N)^2)/N + Y^2/N + 3*C*Y^(-σ)) ≤
      N^(-1/6+δ) := by
  have hn : 0 < N := by linarith
  have hp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  let b := -1/6+δ/2
  have mixed : Y * sqrt N / N ≤ N^b := by
    rw [sqrt_eq_rpow]
    calc
      _ ≤ N^(1/3:ℝ) * N^(1/2:ℝ) / N := by gcongr
      _ = N^((1/3:ℝ)+1/2-1) := by rw [rpow_sub hn, rpow_add hn, rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN (by unfold b; linarith)
  have square : Y^2 / N ≤ N^b := by
    calc
      _ ≤ (N^(1/3:ℝ))^2 / N := by gcongr
      _ = N^((1/3:ℝ)*2-1) := by rw [rpow_sub hn, rpow_mul hn.le, rpow_one, rpow_two]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN (by unfold b; linarith)
  have tail : Y^(-σ) ≤ N^b := by
    calc
      _ ≤ (N^(1/3-δ/4))^(-σ) := rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)
      _ = N^((1/3-δ/4)*(-σ)) := (rpow_mul hn.le _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN (by unfold b; nlinarith)
  calc
    _ = W * (2*C*(log N)^2 * (Y*sqrt N/N) + Y^2/N + 3*C*Y^(-σ)) := by ring
    _ ≤ W * (2*C*(log N)^2 * N^b + N^b + 3*C*N^b) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left mixed (by positivity)) square)
        (mul_le_mul_of_nonneg_left tail (by positivity))) hw
    _ = W * (2*C*(log N)^2 + 1 + 3*C) * N^b := by ring
    _ ≤ N^(δ/2) * N^b := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by rw [← rpow_add hn]; unfold b; ring_nf

end
