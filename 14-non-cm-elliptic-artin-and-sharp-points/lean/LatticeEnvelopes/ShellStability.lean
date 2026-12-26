import ThetaRay
import E6FamilyStability
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section

namespace ShellStability
open Real Finset

-- A common set of weights is used at both exponents.
theorem raise {ι : Type} (w x : ι → ℝ) (a b A B W : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < a) (hab : a ≤ b)
    (hW : HasSum w W)
    (hA : HasSum (fun i => w i * exp (a*x i)) A)
    (hB : HasSum (fun i => w i * exp (b*x i)) B)
    (h : W < A) : A ≤ B := by
  have bound (i : ι) : b*(w i * exp (a*x i)) ≤
      (b-a)*w i + a*(w i * exp (b*x i)) := by
    have k := ThetaRay.chord (x i) 0 a b ha.le hab
    rw [zero_mul, exp_zero] at k
    linarith only [mul_le_mul_of_nonneg_left k (hw i)]
  have k := hasSum_le bound (hA.mul_left b) ((hW.mul_left (b-a)).add (hB.mul_left a))
  apply le_of_mul_le_mul_left _ ha
  linarith only [k,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h.le)]

theorem gaussianMoment {ι : Type} (S : Finset ι) (h : ι → ℝ) (q a : ℝ)
    (hq : 7.8 ≤ q) (hu : q ≤ 8) (ha : 0 ≤ a) (hb : a ≤ 0.09)
    (hz : ∑ i ∈ S, h i = 0) (hh : ∀ i ∈ S, h i ≤ a) :
    S.card + (7.8^2*(1/2-8*a/6))*∑ i ∈ S, h i^2 ≤ ∑ i ∈ S, exp (-(q*h i)) := by
  have H (i : ι) (hi : i ∈ S) :
      1-q*h i+(7.8^2*(1/2-8*a/6))*h i^2 ≤ exp (-(q*h i)) := by
    have u : q*h i ≤ 8*a := (mul_le_mul_of_nonneg_left (hh i hi) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hu ha)
    have v : (7.8:ℝ)^2 ≤ q^2 := by nlinarith
    apply le_trans _ (E6FamilyStability.cubic _)
    have p := mul_le_mul_of_nonneg_right v (show 0 ≤ 1/2-8*a/6 by linarith)
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (q*h i)),
      mul_le_mul_of_nonneg_right p (sq_nonneg (h i))]
  have k := sum_le_sum H
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← mul_sum,hz,mul_zero,sub_zero,mul_one] at k
  exact k

theorem rootRay {ι : Type} (S : Finset ι) (h : ι → ℝ) (q mu r : ℝ)
    (ha : 7.8 ≤ q) (hl : 1 ≤ mu) (hu : 7.8*mu ≤ 8) (hr : 0 < r)
    (hz : ∑ i ∈ S, h i = 0)
    (H : (S.card = 72 ∧ r ≤ 0.105 ∧ (∀ i ∈ S, h i ≤ 0.08) ∧
        ∑ i ∈ S, h i^2 = 3*r ∧ exp (7.8*(mu-1)) ≤ 1+0.93*r) ∨
      (S.card = 126 ∧ r ≤ 0.009 ∧ (∀ i ∈ S, h i ≤ 0.09) ∧
        ∑ i ∈ S, h i^2 = 4*r ∧ exp (7.8*(mu-1)) ≤ 1+0.66*r)) :
    (S.card:ℝ)*(1+0.04*r) < ∑ i ∈ S, exp (q*(1-mu*(1+h i))) := by
  let x := fun i => 1-mu*(1+h i)
  have h0 : (S.card:ℝ)*(1+0.04*r) < ∑ i ∈ S, exp (7.8*x i) := by
    apply lt_of_mul_lt_mul_left _ (exp_pos (7.8*(mu-1))).le
    rw [mul_sum]
    have e (i : ι) : exp (7.8*(mu-1))*exp (7.8*x i) = exp (-(7.8*mu*h i)) := by
      rw [← exp_add]
      unfold x
      congr 1
      ring
    simp_rw [e]
    rcases H with ⟨n,b,hh,s,d⟩|⟨n,b,hh,s,d⟩
    · have t := gaussianMoment S h (7.8*mu) 0.08 (by linarith) hu (by norm_num) (by norm_num) hz hh
      rw [n,s] at t
      rw [n]
      norm_num at t ⊢
      linarith only [hr,t,d,mul_le_mul_of_nonneg_right d hr.le,mul_le_mul_of_nonneg_right b hr.le]
    have t := gaussianMoment S h (7.8*mu) 0.09 (by linarith) hu (by norm_num) (by norm_num) hz hh
    rw [n,s] at t
    rw [n]
    norm_num at t ⊢
    linarith only [hr,t,d,mul_le_mul_of_nonneg_right d hr.le,mul_le_mul_of_nonneg_right b hr.le]
  have t := sum_le_sum (s:=S) (fun i _ => ThetaRay.chord (x i) 0 7.8 q (by norm_num) ha)
  simp only [sub_zero,zero_mul,exp_zero,mul_one,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at t
  have k : (S.card:ℝ) < ∑ i ∈ S, exp (7.8*x i) := by
    have : 0 < (S.card:ℝ) := by rcases H with v|v <;> rw [v.1] <;> norm_num
    exact lt_trans (by nlinarith) h0
  apply h0.trans_le
  change (∑ i ∈ S, exp (7.8*x i)) ≤ ∑ i ∈ S, exp (q*x i)
  linarith only [t,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr k.le)]

theorem gaussianTotal (r root tail ref n : ℝ) (hr : 0 < r) (hn : 72 ≤ n)
    (hroot : n*(1+0.04*r) < root) (ht : ref-0.108*10*r ≤ tail) :
    n+ref < root+tail := by
  linarith only [hr,hroot,ht,mul_le_mul_of_nonneg_right hn hr.le]
end ShellStability

#print axioms ShellStability.raise
#print axioms ShellStability.gaussianMoment
#print axioms ShellStability.rootRay
#print axioms ShellStability.gaussianTotal
