import Mathlib
import DiagonalRamseyBookDescent.DrbPivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {V : Type} {n : ℕ} {X Y : Finset V} {A : V → V → ℝ} {w : V → ℝ}

def ticket (n m e : ℕ) (p L M a h s c d : ℝ) : Prop :=
  0 < n ∧ m+1 = (n+1)*(e+1) ∧ 0 < p ∧ 0 < a ∧ 1 < h ∧ 0 < s ∧ 0 < M ∧ 0 < c ∧
  L ≤ c*a^m*p^e ∧
  M * (1+(h^(n+1)-1)*p)^(n*(e+1)) ≤ d*(h^n-1)*s^m ∧
  (m:ℝ)*s ≤ (m+1:ℝ)+(h^n-1)*m*a*p ∧
  c+d+(m:ℝ)*a*p < (m+1:ℝ)*p

theorem redCharge (f g : V → ℝ) (X : Finset V) {p q L a c F : ℝ}
    (hp : 0 < p) (hq : p ≤ q) (ha : 0 < a) (hc : 0 < c) (hF : 0 < F)
    (hl : L ≤ c*a^n) (h : energy n X g ≤ L*q^n*F) :
    (n+1:ℝ)*(p/q)*pairing n X f g ≤ c*F+(n:ℝ)*a*p*energy n X f := by
  have qp := hp.trans_le hq
  have bound := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (pow_nonneg qp.le _)) hF.le)
  have tg := tangentEnergy n X f g (mul_pos ha qp).le
  have e : (n+1:ℝ)*pairing n X f g ≤ c*F+(n:ℝ)*a*q*energy n X f := by
    apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ha qp) n)
    rw [pow_succ (a*q), mul_pow] at tg
    rw [mul_pow]
    linarith only [tg,bound]
  have pq := (div_le_one qp).mpr hq
  have a1 := mul_le_mul_of_nonneg_left e (div_pos hp qp).le
  have a2 := mul_le_mul_of_nonneg_right pq (mul_pos hc hF).le
  rw [mul_add, show p/q*((n:ℝ)*a*q*energy n X f) = (n:ℝ)*a*p*energy n X f by
    field_simp] at a1
  linarith only [a1,a2]

theorem blueCharge (hn : 0 < n) (f g : V → ℝ) (X : Finset V) {p q u s a d F : ℝ}
    (hu : 0 < u) (hs : 0 < s)
    (hc : (n:ℝ)*s ≤ (n+1:ℝ)+u*n*a*p)
    (h : energy n X (fun i => f i + (u*(p/q))*g i) ≤ d*u*s^n*F) :
    (n+1:ℝ)*(p/q)*pairing n X f g ≤ d*F+(n:ℝ)*a*p*energy n X f := by
  have tg := tangentEnergy n X f (fun i => f i + (u*(p/q))*g i) hs.le
  rw [pairShift, pairSelf hn, pow_succ s] at tg
  have b := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (pow_nonneg hs.le n) (energyNonneg n X f))
  apply le_of_mul_le_mul_left _ (mul_pos hu (pow_pos hs n))
  linarith only [tg,h,b]

theorem chargeContradiction {p q a c d F R B I J : ℝ}
    (hF : 0 < F) (he : R+B = F) (ht : I+J = q*F) (hq : 0 < q)
    (hs : c+d+(n:ℝ)*a*p < (n+1:ℝ)*p)
    (hr : (n+1:ℝ)*(p/q)*I ≤ c*F+(n:ℝ)*a*p*R)
    (hb : (n+1:ℝ)*(p/q)*J ≤ d*F+(n:ℝ)*a*p*B) : False := by
  have h := add_le_add hr hb
  rw [← mul_add, ht, show (n+1:ℝ)*(p/q)*(q*F) = (n+1:ℝ)*p*F by field_simp] at h
  have b := mul_lt_mul_of_pos_right hs hF
  rw [← he] at h b
  linarith only [h,b]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.redCharge
#print axioms DiagonalRamseyBookDescent.blueCharge
#print axioms DiagonalRamseyBookDescent.chargeContradiction
