import Poisson.Limits
import Poisson.Gaussian
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
namespace Poisson.WallSigns

/-- Shift both coordinates by a multiple of a common trial vector. -/
theorem trial (x y z w a b c e f m n k : ℝ) :
    let Q := fun u v => m*u^2+2*k*u*v+n*v^2
    let h := x-c*z
    let j := y-c*w
    2*((c*a+e)*x+(c*b+f)*y)-Q x y =
      c^2*(2*(a*z+b*w)-Q z w) + 2*c*(e*z+f*w) +
      2*((c*(a-m*z-k*w)+e)*h+(c*(b-k*z-n*w)+f)*j)-Q h j := by
  dsimp
  ring

theorem coercive (x y m n k l : ℝ) (hm : l ≤ m) (hn : l ≤ n)
    (hk : 0 ≤ k) (hb : k ≤ 1/2) :
    (l-1/2)*(x^2+y^2) ≤ m*x^2+2*k*x*y+n*y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg y), mul_nonneg hk (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem residual (x y q : ℝ) (hq : 0 < q) : 2*x*y-q*y^2 ≤ x^2/q := by
  rw [le_div_iff₀ hq]
  nlinarith only [sq_nonneg (x-q*y)]

theorem allocate (x y d : ℝ) (hd : 0 < d) :
    (x+y)^2 ≤ (1+1/d)*x^2+(1+d)*y^2 := by
  apply sub_nonneg.mp
  rw [show (1+1/d)*x^2+(1+d)*y^2-(x+y)^2 = (x-d*y)^2/d by field_simp; ring]
  exact div_nonneg (sq_nonneg _) hd.le

theorem shiftedVariance (r I J : ℝ) (hr : 0 < r) :
    r^2*(J/(2*r)-(I/r)^2) = r*J/2-I^2 := by
  field_simp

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

theorem chargePair (x y u v h : ℝ) (ha : 1 ≤ h) (hb : h < x+y) (hc : h < u+v) :
    2 < x+y+u+v := by linarith

/-- Neither low band suffices on its own. -/
theorem twoNeeded (h t : ℝ) (ht : 0 < t) (hb : t < 1/2) (ha : 1 ≤ h) :
    2/3 < 1-t/2 ∧ 0 < (h-1)/2+3*t/10 ∧
    1-49*t/100+((h-1)/2+9*t/25) < h ∧
    h < 1-t/2+((h-1)/2+3*t/10)+((h-1)/2+7*t/20) ∧
    (h-1)/2+31*t/100 ≤ (9/8)*((h-1)/2+3*t/10) ∧
    (h-1)/2+9*t/25 ≤ (9/8)*((h-1)/2+7*t/20) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- If two blocks share their auxiliary sign, the two residual singletons
    cannot both be below the unsigned threshold. -/
theorem shared (y u z v w s a b : ℝ) (hu : y+u < 1) (hv : z+v < 1)
    (hw : w^2 = 1) (hs : s^2 = 1) :
    y+u+z+v < 2 ∧ (w*s*a)*(w*s*b) = a*b := by
  refine ⟨by linarith, ?_⟩
  calc
    _ = w^2*s^2*(a*b) := by ring
    _ = _ := by rw [hw, hs, one_mul, one_mul]

theorem sharedEven (t a : ℝ) (ht : 0 < t) (ha : t < a) :
    2 < 2*(1-t/2)+2*(a/2+3*t/10) ∧ a/2+9*t/25 < a := by
  constructor <;> linarith

theorem alternates (j a : ℝ) (hj : 1 ≤ j) (ha : a^2 ≤ (8/5)^2) :
    j*a^2 < (j+1)*(j+2) := by
  nlinarith only [hj, sq_nonneg j, mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ j)]

theorem pairedTail (j a : ℝ) (hj : 1 ≤ j) (ht : j = 1 ∨ 3 ≤ j) (ha : a^2 < 1/3) :
    18*j*a^2 < (j+1)*(j+2) := by
  have v := mul_lt_mul_of_pos_left ha (by linarith : 0 < j)
  rcases ht with h|h
  · subst j
    norm_num at v ⊢
    linarith
  · nlinarith only [v,h,sq_nonneg (j-3)]

def B : ℚ := (2/3)*(18/17)^2

theorem constants :
    (1/10^18:ℚ) < 23938/10^5 ∧ (23938/10^5:ℚ) < 28441/10^5 ∧
    (12/5:ℚ)^4 > 2^5 ∧ (8/5:ℚ)^2/8 < 1/3 ∧ (1/3:ℚ)*(18/17)^4 < 1 ∧
    (3/2*B)^4*3^3 < 8^2 ∧ (1/3:ℚ)*(3*(4/5)*B/8)^2 < 1/50 ∧
    (1:ℚ)-1/3+1/5-1/7+1/9-1/11+1/13-1/15 > 3/4 ∧
    (41619/100000:ℚ) < 4163/10000 ∧ (6999/5000:ℚ) < 14/10 ∧
    (3293/2500:ℚ) < 132/100 := by decide +kernel

theorem perturb (G L F P : ℝ) (hG : 0 ≤ G) (hF : F ≤ L*G)
    (hP : P-F ≤ (2/10^9)*G) :
    P ≤ (L+1/10^8)*G := by linarith

#print axioms trial
#print axioms coercive
#print axioms residual
#print axioms allocate
#print axioms shiftedVariance
#print axioms noDirectMode
#print axioms difference
#print axioms absorb
#print axioms chargePair
#print axioms twoNeeded
#print axioms shared
#print axioms sharedEven
#print axioms alternates
#print axioms pairedTail
#print axioms constants
#print axioms perturb
end Poisson.WallSigns
