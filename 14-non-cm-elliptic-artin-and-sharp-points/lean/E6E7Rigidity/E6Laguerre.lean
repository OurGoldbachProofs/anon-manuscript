import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace E6Laguerre
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def K (a n : ℕ) (x t : ℝ) := Real.exp (-x*t) * t^n / (1+t)^(n+a+1)
def I (a n : ℕ) (x : ℝ) := ∫ t in Ioi (0:ℝ), K a n x t

theorem bounds (a n : ℕ) (x t : ℝ) (ht : 0 < t) :
    0 < K a n x t ∧ K a n x t ≤ Real.exp (-x*t) := by
  unfold K
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (pow_le_pow_left₀ ht.le (show t ≤ 1+t by linarith) n).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) (by omega))

theorem integrableK (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (K a n x) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0) ?_ ?_
  · exact Measurable.aestronglyMeasurable (by unfold K; fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hp,hu⟩ := bounds a n x t ht
    rw [Real.norm_of_nonneg hp.le]
    exact hu

theorem posI (a n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < I a n x := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi 0)] K a n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (bounds a n x t ht).1.le
  apply (setIntegral_pos_iff_support_of_nonneg_ae h (integrableK a n hx)).mpr
  have he : Function.support (K a n x) ∩ Ioi 0 = Ioi 0 := by
    exact inter_eq_self_of_subset_right (fun t ht => (bounds a n x t ht).1.ne')
  rw [he, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem decay (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (K a n x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_neg_of_pos hx) tendsto_id)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (bounds a n x t ht).1.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (bounds a n x t ht).2

theorem first (a : ℕ) {x : ℝ} (hx : 0 < x) :
    x * I a 0 x + (a+1:ℝ) * I (a+1) 0 x = 1 := by
  let f := fun t => (-x) * K a 0 x t - (a+1:ℝ) * K (a+1) 0 x t
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt (K a 0 x) (f t) t := by
    intro t ht
    have h : 0 < 1+t := by linarith [show 0 ≤ t from ht]
    have he := ((hasDerivAt_id' t).const_mul (-x)).exp
    have hp := ((hasDerivAt_id' t).const_add 1).pow (0+a+1)
    convert (he.mul (hasDerivAt_const t (1:ℝ))).div hp (by simp only [Pi.pow_apply]; positivity) using 1
    · funext t; simp [K]
    · simp only [Pi.pow_apply,Pi.mul_apply,f,K,pow_zero,Nat.zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      simp only [pow_succ]
      field_simp
      ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((integrableK a 0 hx).const_mul _).sub ((integrableK (a+1) 0 hx).const_mul _))
    (decay a 0 hx)
  unfold f at h
  rw [integral_sub ((integrableK a 0 hx).const_mul _) ((integrableK (a+1) 0 hx).const_mul _),
      integral_const_mul,integral_const_mul] at h
  have h0 : K a 0 x 0 = 1 := by simp [K]
  rw [h0] at h
  unfold I
  linarith

theorem second (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    (x + 2*n + a + 3) * I a (n+1) x - (n+1:ℝ)*I a n x =
    (n+a+2:ℝ) * I a (n+2) x := by
  let f := fun t => (n+1:ℝ)*K a n x t + (n+a+2:ℝ)*K a (n+2) x t -
      (x + 2*n + a + 3)*K a (n+1) x t
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt (K a (n+1) x) (f t) t := by
    intro t ht
    have h : 0 < 1+t := by linarith [show 0 ≤ t from ht]
    have he := ((hasDerivAt_id' t).const_mul (-x)).exp
    have hp := ((hasDerivAt_id' t).const_add 1).pow (n+1+a+1)
    convert (he.mul ((hasDerivAt_id' t).pow (n+1))).div hp (by simp only [Pi.pow_apply]; positivity) using 1
    · funext t; simp [K]
    · simp only [Pi.pow_apply,Pi.mul_apply,f,K,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
        show n+2+a=n+1+a+1 by omega, show n+1+a=n+a+1 by omega,pow_succ]
      field_simp
      ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((((integrableK a n hx).const_mul _).add ((integrableK a (n+2) hx).const_mul _)).sub
    ((integrableK a (n+1) hx).const_mul _)) (decay a (n+1) hx)
  unfold f at h
  rw [integral_sub (by exact (((integrableK a n hx).const_mul _).add
       ((integrableK a (n+2) hx).const_mul _))) ((integrableK a (n+1) hx).const_mul _),
      integral_add ((integrableK a n hx).const_mul _) ((integrableK a (n+2) hx).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul] at h
  have h0 : K a (n+1) x 0 = 0 := by simp [K]
  rw [h0] at h
  unfold I
  linarith

theorem shift (a : ℕ) {x : ℝ} (hx : 0 < x) :
    I a 1 x = I a 0 x - I (a+1) 0 x := by
  unfold I
  rw [← integral_sub (integrableK a 0 hx) (integrableK (a+1) 0 hx)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have h : 0 < 1+t := by linarith [show 0 < t from ht]
  simp only [K,pow_zero,Nat.zero_add,show 1+a=a+1 by omega,pow_succ]
  field_simp
  ring

def U (a : ℕ) (x u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | n+2 => (x+2*n+a+3) * U a x u v (n+1) -
      (n+1:ℝ)*(n+a+1:ℝ) * U a x u v n

def P (a : ℕ) (x : ℝ) := U a x 0 a.factorial
def Q (a : ℕ) (x : ℝ) := U a x 1 (x+a+1)
def F (a n : ℕ) (x : ℝ) := P a x n / Q a x n

theorem qGrow (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < Q a x n ∧ (n+a+1:ℝ) * Q a x n ≤ Q a x (n+1) := by
  induction n with
  | zero =>
    simp only [Q,U,Nat.cast_zero]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h,k⟩ := ih
    have hp : 0 < Q a x (n+1) := lt_of_lt_of_le (by positivity) k
    refine ⟨hp,?_⟩
    rw [show Q a x (n+2) = _ from U.eq_3 ..]
    push_cast
    unfold Q at hp k ⊢
    linarith only [mul_pos hx hp,mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ n+1 by positivity)]

theorem remainder (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    Q a x n * (a.factorial * I a 0 x) - P a x n =
      ((a+n).factorial:ℝ) * I a n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q,P,U]
  | one =>
    simp only [Q,P,U,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,shift a hx]
    linear_combination (a.factorial:ℝ) * first a hx
  | more n e g =>
    have hf := second a n hx
    rw [← Nat.add_assoc] at g
    simp only [Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one] at g
    rw [show Q a x (n+2) = _ from U.eq_3 ..,show P a x (n+2) = _ from U.eq_3 ..]
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    unfold Q P at e g
    linear_combination (x+2*n+a+3)*g - (n+1)*(n+a+1)*e +
        (n+a+1)*((a+n).factorial:ℝ)*hf

theorem lower (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    F a n x < a.factorial * I a 0 x := by
  rw [F,div_lt_iff₀ (qGrow a n hx).1, mul_comm, ← sub_pos,remainder a n hx]
  exact mul_pos (by positivity) (posI a n hx)

theorem bracket (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    F 1 m x < I 1 0 x ∧ F 1 n x < I 1 0 x ∧ I 1 0 x < (1-F 2 n x)/x := by
  have e := first 1 hx
  have k := lower 2 n hx
  norm_num at e
  rw [show (↑(Nat.factorial 2):ℝ) = 2 by norm_num [Nat.factorial]] at k
  refine ⟨by simpa only [Nat.factorial_one,Nat.cast_one,one_mul] using lower 1 m hx,by simpa only [Nat.factorial_one,Nat.cast_one,one_mul] using lower 1 n hx,?_⟩
  rw [lt_div_iff₀ hx]
  linarith

theorem stieltjes {x : ℝ} (hx : 0 < x) :
    F 1 24 x < I 1 0 x ∧ F 1 80 x < I 1 0 x ∧ I 1 0 x < (1-F 2 80 x)/x :=
  bracket 80 24 hx
end
end E6Laguerre

#print axioms E6Laguerre.bounds
#print axioms E6Laguerre.integrableK
#print axioms E6Laguerre.posI
#print axioms E6Laguerre.decay
#print axioms E6Laguerre.first
#print axioms E6Laguerre.second
#print axioms E6Laguerre.shift
#print axioms E6Laguerre.qGrow
#print axioms E6Laguerre.remainder
#print axioms E6Laguerre.lower
#print axioms E6Laguerre.bracket
#print axioms E6Laguerre.stieltjes
