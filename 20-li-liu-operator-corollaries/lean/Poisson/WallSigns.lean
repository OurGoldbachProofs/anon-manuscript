import Poisson.Limits
import Poisson.Gaussian
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
namespace Poisson.WallSigns

/-- The two child prices can be raised separately when bounding the rebate below. -/
theorem change (m M n u v q : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hd : 0 < m*n-u*v*q^2/4) (he : 0 < M*n-u*v*q^2/4) :
    (u/m - (n*u+m*v-q*u*v)/(m*n-u*v*q^2/4)) -
    (u/M - (n*u+M*v-q*u*v)/(M*n-u*v*q^2/4)) =
    (M-m)*u*(1/(m*M) -
      (n-v*q/2)/(m*n-u*v*q^2/4)*((n-v*q/2)/(M*n-u*v*q^2/4))) := by
  generalize hd1 : m*n-u*v*q^2/4 = D at hd ⊢
  generalize he1 : M*n-u*v*q^2/4 = E at he ⊢
  field_simp
  subst D
  subst E
  ring

theorem rebate (m M u z w : ℝ) (hu : 0 ≤ u) (h : m ≤ M)
    (hz : z ≤ 1/m) (hw : w ≤ 1/M) (hp : 0 ≤ w) (hm : 0 < m) :
    0 ≤ (M-m)*u*(1/(m*M)-z*w) := by
  apply mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hu)
  apply sub_nonneg.mpr
  rw [one_div, mul_inv]
  simpa only [one_div] using mul_le_mul hz hw hp (by positivity)

theorem tangent (a b s c d j t : ℝ) (hs : a ≤ s) (ht : s ≤ b)
    (hd : 0 ≤ d) (hj : 0 ≤ t) :
    c*(j+t*(b-s))+d*j*(s-a) ≤ (c+d*(s-a))*(j+t*(b-s)) := by
  nlinarith only [mul_nonneg (mul_nonneg hd hj)
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht))]

theorem quadraticGap (A B C a b t p : ℝ) (h : A ≤ p) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : p*(b-a)^2/4 ≤ A*a^2+B*a+C) (hr : p*(b-a)^2/4 ≤ A*b^2+B*b+C) :
    let s := (1-t)*a+t*b
    0 ≤ A*s^2+B*s+C := by
  dsimp
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),
    mul_nonneg hp (mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg (b-a))),
    mul_nonneg (sub_nonneg.mpr h)
      (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b)))]

/-- Twelve times the variance of A*t + B*t^2/2 on the unit interval. -/
theorem variance (A B : ℝ) :
    12*(A^2/3+A*B/4+B^2/20-(A/2+B/6)^2) = A^2+A*B+4*B^2/15 := by ring

/-- An extra nonconstant coordinate has no effect in the central pairing. -/
theorem noDirectMode (w a b c d : ℝ) (hc : c=0) (hd : d=0) :
    w*(a+c)*(b+d) = w*a*b := by rw [hc,hd,add_zero,add_zero]

theorem difference (L z d A s : ℝ) (hd : 0 < L-z*d) (ha : 0 < L-z*A) :
    (d-s)/(4*(L-z*d))-(A-s)/(4*(L-z*A)) =
    (L-z*s)*(d-A)/(4*(L-z*d)*(L-z*A)) := by
  generalize hd1 : L-z*d = D at hd ⊢
  generalize ha1 : L-z*A = E at ha ⊢
  field_simp
  subst D
  subst E
  ring

theorem absorb (L z d A H τ : ℝ) (hd : 0 < L-z*d) (ha : 0 < L-z*A)
    (hu : 0 < H-d) (he : A ≤ d) (h : (H-d)*L ≤ 4*τ*(L-z*d)*(L-z*A)) :
    L*(d-A)/(4*(L-z*d)*(L-z*A)) ≤ τ*(d-A)/(H-d) := by
  rw [div_le_div_iff₀ (by positivity) hu]
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)]

/-- Each unpaired low coordinate must pay at least the missing support. -/
theorem chargePair (x y u v h : ℝ) (ha : 1 ≤ h) (hb : h < x+y) (hc : h < u+v) :
    2 < x+y+u+v := by linarith

theorem clippedBand (h e t : ℝ) (he : 0 < e) (ht : 0 < t) (hb : t < 1)
    (ha : 1 ≤ h) :
    2/3 < 1-t/3 ∧ 0 < h-1+e+t/2 ∧
    h < (h-1+e+t/2)+(1-t/3) ∧ h-1+e+t ≤ 2*(h-1+e+t/2) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Absolute ratios of successive odd Hermite contributions are strictly below one. -/
theorem alternates (j a : ℝ) (hj : 1 ≤ j) (ha : a^2 ≤ (7/5)^2) :
    j*a^2 < (j+1)*(j+2) := by
  nlinarith only [hj, sq_nonneg j, mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ j)]

/-- Two disjoint low directions give a product of signs. -/
theorem pairedTail (j a : ℝ) (hj : 1 ≤ j) (ha : a^2 ≤ (1/2)^2) :
    16*j*a^2 < (j+1)*(j+2) := by
  nlinarith only [hj, sq_nonneg (j-1/2), mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ j)]

theorem twoClip :
    ((7/5:ℚ)^2/8 < (1/2)^2) ∧
    (1-1/16:ℚ)*(16/15)=1 ∧ (16/15:ℚ)^2*(1/2) < 1 ∧
    (1/2:ℚ) < 9/16 ∧ (9/16:ℚ) < 3/4 ∧ (3/4:ℚ) < 27/32 ∧
    (27/32:ℚ) < 1 ∧ (9/16:ℚ) = (9/8)*(1/2) ∧ (27/32:ℚ) = (9/8)*(3/4) := by
  decide +kernel

theorem perturb (G L F P : ℝ) (hG : 0 ≤ G) (hF : F ≤ L*G)
    (hP : P-F ≤ (2/10^6)*G) :
    P ≤ (L+1/10^5)*G := by linarith

#print axioms change
#print axioms rebate
#print axioms tangent
#print axioms quadraticGap
#print axioms variance
#print axioms noDirectMode
#print axioms difference
#print axioms absorb
#print axioms chargePair
#print axioms clippedBand
#print axioms alternates
#print axioms pairedTail
#print axioms twoClip
#print axioms perturb
end Poisson.WallSigns
