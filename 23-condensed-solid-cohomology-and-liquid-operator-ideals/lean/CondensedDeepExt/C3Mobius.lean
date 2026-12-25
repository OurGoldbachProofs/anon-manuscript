import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import CondensedDeep.IdentityFlags

/-! Finite differences on a geometric grid. -/

noncomputable section
open Polynomial Finset
namespace CondensedDeepExt.C3Mobius

variable {q k j d : ℕ}

def differences (q k : ℕ) : Polynomial ℝ :=
  ∏ i ∈ range k, (1-C ((q:ℝ)^i)*X)

def μ (q k j : ℕ) : ℝ := (differences q k).coeff j

lemma degree_le (q k : ℕ) : (differences q k).natDegree ≤ k := by
  unfold differences
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ range k, (1:ℕ)) (sum_le_sum fun i _ => ?_) (by simp)
  exact (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))

lemma coeff_high (q : ℕ) (hj : k < j) : μ q k j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((degree_le q k).trans_lt hj)

lemma mu_zero (q k : ℕ) : μ q k 0 = 1 := by
  simp [μ,differences,coeff_zero_eq_eval_zero,eval_prod]

lemma coeff_step (q k j : ℕ) : μ q (k+1) (j+1) = μ q k (j+1) - μ q k j * (q:ℝ)^k := by
  rw [μ,differences,prod_range_succ,mul_sub,mul_one,← mul_assoc,
    coeff_sub,coeff_mul_X,coeff_mul_C]
  rfl

theorem moment (hq : 11 ≤ q) (k d : ℕ) :
    (∑ j ∈ range (k+1), μ q k j * (((q:ℝ)⁻¹)^j)^d) =
      if d < k then 0 else ∏ i ∈ range k, (1-((q:ℝ)⁻¹)^(d-i)) := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he (j : ℕ) : (((q:ℝ)⁻¹)^j)^d = (((q:ℝ)⁻¹)^d)^j := by
    rw [← pow_mul,← pow_mul,mul_comm]
  simp_rw [he,μ]
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (degree_le q k)),differences,eval_prod]
  simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X]
  split
  next hd =>
    exact prod_eq_zero (mem_range.mpr hd) (by rw [inv_pow,mul_inv_cancel₀ (by positivity),sub_self])
  next hd =>
    refine prod_congr rfl fun i hi => ?_
    have hi' : i ≤ d := by have := mem_range.mp hi; omega
    rw [inv_pow,inv_pow,pow_sub₀ _ hq₀.ne' hi',mul_inv_rev,inv_inv]

theorem annihilate (hq : 11 ≤ q) {p : Polynomial ℝ} (hp : p.natDegree < k)
    {f : ℕ → ℝ} (hf : ∀ j ≤ k, f j = p.eval (((q:ℝ)⁻¹)^j)) :
    ∑ j ∈ range (k+1), μ q k j * f j = 0 := by
  calc
    _ = ∑ j ∈ range (k+1), ∑ d ∈ range k, p.coeff d * (μ q k j * (((q:ℝ)⁻¹)^j)^d) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hf _ (Nat.le_of_lt_succ (mem_range.mp hj)), eval_eq_sum_range' hp,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun d hd => ?_
      rw [← mul_sum,moment hq,ite_eq_left (mem_range.mp hd),mul_zero]

lemma block_control {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hd : k ≤ d) :
    1-2*x^(d+1-k) ≤ ∏ i ∈ range k, (1-x^(d-i)) := by
  induction k with
  | zero =>
    rw [prod_range_zero]
    exact sub_le_self _ (by positivity)
  | succ k ih =>
    have h : x^(d-k) ≤ 1 := pow_le_one₀ hx (by linarith)
    rw [prod_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr h))
    rw [show d+1-(k+1) = d-k by omega,show d+1-k = d-k+1 by omega,pow_succ]
    nlinarith only [show 0 ≤ x^(d-k) by positivity,show 0 ≤ x^(d-k)*x*x^(d-k) by positivity,
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ x^(d-k) by positivity)]

theorem moment_lower (hq : 11 ≤ q) (hd : k ≤ d) :
    1/2 ≤ ∑ j ∈ range (k+1), μ q k j * (((q:ℝ)⁻¹)^j)^d := by
  have hq₄ : 4 ≤ (q:ℝ) := by exact_mod_cast (show 4 ≤ q by omega)
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hx : (q:ℝ)⁻¹ ≤ 1/4 := by rw [one_div]; exact (inv_le_inv₀ hq₀ (by norm_num)).mpr hq₄
  rw [moment hq,ite_eq_right (not_lt_of_ge hd)]
  refine le_trans ?_ (block_control (by positivity) hx hd)
  have h := pow_le_pow_of_le_one (by positivity : 0 ≤ (q:ℝ)⁻¹)
    (show (q:ℝ)⁻¹ ≤ 1 by linarith) (show 1 ≤ d+1-k by omega)
  rw [pow_one] at h
  linarith

def exponent (k j : ℕ) := j*k-j*(j+1)/2

lemma exp_upper (hj : j ≤ k) :
    exponent (k+1) (j+1) = exponent k j + k := by
  have : j * (j+1) ≤ 2 * (j*k) := by
    cases j
    · simp
    · nlinarith
  unfold exponent
  rw [show (j+1)*(k+1) = j*k + k + (j+1) by ring,
    show (j+1)*(j+1+1) = j*(j+1)+2*(j+1) by ring]
  omega

lemma exp_lower (hj : j ≤ k) : exponent (k+1) j = exponent k j + j := by
  have : j * (j+1) ≤ 2 * (j*k) := by
    cases j
    · simp
    · nlinarith
  unfold exponent
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma sharp (hq : 11 ≤ q) (hj : j ≤ k) :
    |μ q k j| ≤ (2-((q:ℝ)⁻¹)^j) * (q:ℝ)^exponent k j := by
  have hq₃ : 3 ≤ (q:ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
  have hq₀ : 0 < (q:ℝ) := by linarith
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    norm_num [this,mu_zero,exponent]
  | succ k ih =>
    cases j with
    | zero => norm_num [mu_zero,exponent]
    | succ j =>
      let E := exponent (k+1) (j+1)
      have hu : |μ q k (j+1)| ≤ 2 * ((q:ℝ)⁻¹)^(j+1) * (q:ℝ)^E := by
        by_cases hj' : j+1 ≤ k
        · have he : ((q:ℝ)⁻¹)^(j+1) * (q:ℝ)^E = (q:ℝ)^exponent k (j+1) := by
            unfold E
            rw [exp_lower hj',pow_add (q:ℝ) _ (j+1),inv_pow,mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
          rw [mul_assoc,he]
          exact (ih hj').trans (mul_le_mul_of_nonneg_right
            (sub_le_self _ (by positivity)) (by positivity))
        rw [coeff_high q (lt_of_not_ge hj'),abs_zero]
        positivity
      have hv : |μ q k j * (q:ℝ)^k| ≤ (2-((q:ℝ)⁻¹)^j) * (q:ℝ)^E := by
        unfold E
        rw [exp_upper (by omega),pow_add,← mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ)^k)]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      have hw : 3 * ((q:ℝ)⁻¹)^(j+1) ≤ ((q:ℝ)⁻¹)^j := by
        refine (mul_le_mul_of_nonneg_right hq₃ (by positivity : 0 ≤ ((q:ℝ)⁻¹)^(j+1))).trans_eq ?_
        rw [pow_succ,mul_left_comm,mul_inv_cancel₀ hq₀.ne',mul_one]
      rw [coeff_step]
      refine (abs_sub _ _).trans ((add_le_add hu hv).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem coeff_bound (hq : 11 ≤ q) (hj : j ≤ k) :
    |μ q k j| ≤ 2*(q:ℝ)^(j*k-j*(j+1)/2) :=
  (sharp hq hj).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))

end CondensedDeepExt.C3Mobius
