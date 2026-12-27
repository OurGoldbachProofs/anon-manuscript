module
public import DualSmaleMeanValue.DsmBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

open Metric

lemma lucas_radius {F : ℂ[X]} {v : ℂ} {R : ℝ} (h : F.derivative.eval v = 0)
    (hn : F.derivative ≠ 0) (hb : ∀ x : ℂ, F.eval x = 0 → ‖x‖ ≤ R) : ‖v‖ ≤ R := by
  have hp : 0 < F.degree := natDegree_pos_iff_degree_pos.mp
    (Nat.pos_of_ne_zero (mt derivative_eq_zero.mpr hn))
  have hs : F.rootSet ℂ ⊆ closedBall (0:ℂ) R := by
    intro x hx
    rw [mem_rootSet, coe_aeval_eq_eval] at hx
    simpa using hb x hx.2
  have hd : v ∈ F.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨hn,h⟩
  have ht := convexHull_min hs (convex_closedBall (0:ℂ) R)
    (rootSet_derivative_subset_convexHull_rootSet hp hd)
  simpa using ht

lemma sparse_radius {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (A B z : ℂ) (hz : z ≠ 0)
    (hmin : ∀ x : ℂ, 1 + A*x^m + B*x^(m+k) = 0 → ‖z‖ ≤ ‖x‖) :
    (k : ℝ) * ‖A*z^m‖ ≤ (↑(m+k : ℕ):ℝ) := by
  by_cases ha : A = 0
  · simp [ha]; positivity
  let F := (X:ℂ[X])^(m+k) + C A * X^k + C B
  have hp : F.natDegree = m+k := by
    rw [show F = _ from rfl, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    rw [natDegree_C_mul ha,natDegree_X_pow,natDegree_X_pow]
    omega
  have hn : F.derivative ≠ 0 := by rw [Ne,derivative_eq_zero,hp]; omega
  have hr (x : ℂ) (hx : F.eval x = 0) : ‖x‖ ≤ ‖z‖⁻¹ := by
    by_cases hx0 : x = 0
    · rw [hx0,norm_zero]; positivity
    have he : 1 + A*x⁻¹^m + B*x⁻¹^(m+k) = 0 := by
      simp only [F, eval_add, eval_mul, eval_pow, eval_X, eval_C, pow_add] at hx
      rw [pow_add, inv_pow, inv_pow]
      field_simp
      linear_combination hx
    have hm' := hmin _ he
    rw [norm_inv] at hm'
    exact (le_inv_comm₀ (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hz)).mpr hm'
  have hd : (↑(m+k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m+k ≠ 0 by omega)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(k:ℂ)*A/(↑(m+k : ℕ):ℂ)) hm
  have hder : F.derivative.eval v = 0 := by
    simp only [F,map_add,derivative_C,add_zero,derivative_X_pow,derivative_C_mul,
      eval_add,eval_mul,eval_pow,eval_C,eval_X]
    rw [show m+k-1 = m+(k-1) by omega, pow_add, hv]
    field_simp
    ring
  have hrad := lucas_radius hder hn hr
  have hle : ‖v*z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hrad (norm_nonneg z)).trans_eq
      (inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne')
  have e : ((m+k : ℕ):ℂ)*(v*z)^m = -(k:ℂ)*(A*z^m) := by
    rw [mul_pow, hv]
    field_simp
  have ew := congrArg norm e
  simp only [norm_mul, norm_neg, Complex.norm_natCast, norm_pow] at ew
  rw [norm_mul, norm_pow, ← ew]
  have hpow := pow_le_one₀ (norm_nonneg _) hle (n:=m)
  rw [norm_mul] at hpow
  exact mul_le_of_le_one_right (by positivity) hpow

def tri (a b : ℂ) (m k : ℕ) : ℂ[X] :=
  X + C a * X^(m+1) + C b * X^(m+k+1)

lemma tri_normal (a b : ℂ) (hb : b ≠ 0) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Normal (tri a b m k) (m+k+1) := by
  refine ⟨?_,by simp [tri],?_⟩
  · rw [tri,natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul hb,natDegree_X_pow]
    rw [natDegree_C_mul hb,natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · rw [natDegree_X]; omega
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C,natDegree_X_pow]; omega
  · simp [tri,zero_pow hm.ne',
      zero_pow (show m+k ≠ 0 by omega)]

lemma tri_crit (a b x : ℂ) (m k : ℕ) :
    Crit (tri a b m k) x ↔
      1 + (a * ((m:ℂ)+1))*x^m + (b * (((m+k:ℕ):ℂ)+1))*x^(m+k) = 0 := by
  simp [Crit,tri,mul_assoc]

theorem tri_nearest (a b : ℂ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {z : ℂ} (hz : Crit (tri a b m k) z)
    (hmin : ∀ x : ℂ, Crit (tri a b m k) x → ‖z‖ ≤ ‖x‖) :
    (↑(m+k:ℕ):ℝ) * (m:ℝ) / ((m:ℝ)+1) ≤
      ((↑(m+k:ℕ):ℝ)+1)*‖(tri a b m k).eval z / z‖ := by
  have zn : z ≠ 0 := by
    intro e
    rw [tri_crit,e,zero_pow hm.ne',zero_pow (by omega : m+k ≠ 0)] at hz
    simp at hz
  have rad := sparse_radius hm hk (a*((m:ℂ)+1)) (b*(((m+k:ℕ):ℂ)+1)) z zn
    (fun x hx => hmin x ((tri_crit _ _ _ _ _).mpr hx))
  have t : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by norm_cast
  rw [mul_right_comm a, norm_mul, t, ← mul_assoc] at rad
  have e : (((m+k:ℕ):ℂ)+1)*((tri a b m k).eval z / z) =
      ((m+k:ℕ):ℂ) + (k:ℂ)*(a*z^m) := by
    rw [tri_crit] at hz
    simp only [tri,eval_add,eval_mul,eval_pow,eval_X,eval_C,pow_succ]
    push_cast at hz ⊢
    field_simp
    linear_combination hz
  have h := norm_sub_norm_le (((m+k:ℕ):ℂ)) (-(k:ℂ)*(a*z^m))
  rw [neg_mul,sub_neg_eq_add, ← e, norm_neg,norm_mul,norm_mul (((m+k:ℕ):ℂ)+1),
    Complex.norm_natCast,Complex.norm_natCast,
    show ‖((m+k:ℕ):ℂ)+1‖ = ((m+k:ℕ):ℝ)+1 by norm_cast] at h
  apply le_trans _ h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem tri_strict (a b : ℂ) (hb : b ≠ 0) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hd : 3 ≤ m+k) : Large (tri a b m k) (m+k+1) := by
  have hn := tri_normal a b hb hm hk
  obtain ⟨z,hz,hmin⟩ := hn.nearest (by omega)
  refine ⟨z,hn.crit_ne hz,hz,?_⟩
  rw [Nat.cast_succ,div_lt_iff₀ (by positivity),mul_comm]
  apply lt_of_lt_of_le _ (tri_nearest a b hm hk hz hmin)
  rw [lt_div_iff₀ (by positivity)]
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (3:ℝ) ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast hd
  nlinarith

#print axioms lucas_radius
#print axioms sparse_radius
#print axioms tri_normal
#print axioms tri_crit
#print axioms tri_nearest
#print axioms tri_strict

end DualSmaleMeanValue
