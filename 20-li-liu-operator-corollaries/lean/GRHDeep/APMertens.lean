module

public import GRHDeep.APTail

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open Real Filter GRHPillars
open scoped Topology

/-- Mertens' constant for a single class. The limit is taken with the modulus fixed. -/
def apMertensConstant (q a : ℕ) : ℝ := limUnder atTop (AP.centered q a)

/-- The bias between two classes. -/
def apMertensBias (q a b : ℕ) : ℝ := apMertensConstant q a - apMertensConstant q b

theorem ap_mertens_limit (hg : PrimitiveGRH) (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) :
    Tendsto (fun x => reciprocalPrimes q a x - log (log x) / q.totient)
      atTop (𝓝 (apMertensConstant q a)) :=
  (AP.cauchy hg hq ha).le_nhds_lim

theorem ap_mertens_difference_limit (hg : PrimitiveGRH) (q a b : ℕ) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    Tendsto (fun x => reciprocalPrimes q a x - reciprocalPrimes q b x)
      atTop (𝓝 (apMertensBias q a b)) := by
  simpa only [sub_sub_sub_cancel_right, apMertensBias] using
    (ap_mertens_limit hg q a hq ha).sub (ap_mertens_limit hg q b hq hb)

/-- The exact integrated error envelope, including the contribution at the cutoff. -/
theorem ap_mertens_tail (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |reciprocalPrimes q a x - log (log x) / q.totient - apMertensConstant q a| ≤
      4 * 10^18 * (3 * log x + 4) / √x := by
  have h : Tendsto (AP.centered q a) atTop (𝓝 (apMertensConstant q a)) :=
    ap_mertens_limit hg q a hq ha
  rw [abs_sub_comm]
  refine (le_of_tendsto ((h.sub_const (AP.centered q a x)).abs)
    (b := AP.edge x + AP.tail x) ?_).trans_eq ?_
  · filter_upwards [eventually_ge_atTop x] with y hy
    exact AP.increment hg hx hy hq ha
  unfold AP.edge AP.tail
  ring

/-- Uniform AP Mertens estimate for every positive modulus, including q > x. -/
theorem ap_mertens_uniform (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |reciprocalPrimes q a x - log (log x) / q.totient - apMertensConstant q a| ≤
      16 * 10^18 * log (3*x) / √x := by
  refine (ap_mertens_tail hg x q a hx hq ha).trans ?_
  rw [log_mul (by norm_num) (by linarith)]
  exact div_le_div_of_nonneg_right (by linarith only [AP.half_log hx, log_three_gt_d9])
    (sqrt_nonneg _)

theorem ap_mertens_difference (hg : PrimitiveGRH) (x : ℝ) (q a b : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) (hb : b.Coprime q) :
    |reciprocalPrimes q a x - reciprocalPrimes q b x - apMertensBias q a b| ≤
      32 * 10^18 * log (3*x) / √x := by
  have h := (abs_sub _ _).trans (add_le_add (ap_mertens_uniform hg x q a hx hq ha)
    (ap_mertens_uniform hg x q b hx hq hb))
  unfold apMertensBias
  convert h using 2 <;> ring_nf

/-- For x below 2 in the classical range q ≤ x, the only modulus is one. -/
theorem ap_mertens_difference_uniform (hg : PrimitiveGRH) (x : ℝ) (q a b : ℕ)
    (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q) (hb : b.Coprime q) :
    |reciprocalPrimes q a x - reciprocalPrimes q b x - apMertensBias q a b| ≤
      32 * 10^18 * log (3*x) / √x := by
  rcases le_or_gt 2 x with hx|hx
  · exact ap_mertens_difference hg x q a b hx hq ha hb
  have hq2 : q < 2 := by exact_mod_cast (hqx.trans_lt hx)
  have hq1 : q = 1 := by omega
  subst q
  have he : reciprocalPrimes 1 a = reciprocalPrimes 1 b := by
    funext y
    simp [reciprocalPrimes, Nat.mod_one]
  have hB : apMertensBias 1 a b = 0 := by
    apply tendsto_nhds_unique (ap_mertens_difference_limit hg 1 a b hq ha hb)
    simp only [he, sub_self]
    exact tendsto_const_nhds
  have hx1 : 1 ≤ x := by simpa using hqx
  have hl := GRHApplications.Linnik.one_le_log_three_mul hx1
  rw [he, sub_self, hB, sub_zero, abs_zero]
  positivity

end
end GRHDeep
