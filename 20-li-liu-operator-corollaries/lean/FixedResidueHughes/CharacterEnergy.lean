import FixedResidueHughes.TraceRange
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FixedResidueHughes
open Finset

/-- Orthogonality before taking absolute values. The two tables can be
a character table and its complex conjugate. -/
theorem characterEnergy {I J K : Type} [Fintype I] [Fintype J]
    [DecidableEq J] [CommSemiring K] (A B : I → J → K) (a b : J → K) (c : K)
    (h : ∀ j k, (∑ i, A i j * B i k) = if j=k then c else 0) :
    (∑ i, (∑ j, a j*A i j) * (∑ k, b k*B i k)) =
    c * ∑ j, a j*b j := by
  calc
    _ = ∑ i, ∑ j, ∑ k, (a j*b k)*(A i j * B i k) := by
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = ∑ j, ∑ k, a j*b k * ∑ i, A i j * B i k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by simp [h,mul_sum, mul_comm]

theorem restrictedEnergy {I : Type} (s t : Finset I) (w : I → ℚ)
    (h : s ⊆ t) :
    (∑ i ∈ s, w i)^2 ≤ s.card * ∑ i ∈ t, (w i)^2 := by
  have hs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℚ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg (w i))) (by positivity))

theorem compatibleFamily (δ r a : ℚ) (hr : δ < r) (ha : 2*δ < a) :
    1/2-r < 1-(basePower δ r+2*r) ∧
    1/2-a/2 < 1-(basePower δ r+2*r) := by
  unfold basePower
  constructor <;> linarith

theorem supportObstruction (m n d p q : ℚ) (hw : 0 < m)
    (hd : 0 < d) (hp : 0 < p)
    (hs : n*q < d*p^2) :
    m*n*q/(d*p^2) < m := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_left hs hw]

theorem sharedFactorCost (r b g : ℚ) (hg : 0 < g) (h : g ≤ r) (hr : r < b) :
    -g < 0 ∧ g-b < 0 := by constructor <;> linarith

theorem denominatorDeletion (s d v : ℚ) (he : 0 < d) :
    s-2*v + v ≤ s-v ∧ s-d < s := by constructor <;> linarith

theorem logarithmicLargeSieve (d b f c : ℚ) (hf : c ≤ f) (hd : f ≤ d)
    (h : d ≤ b-c) : f+b ≤ 2*b-c ∧ 2*b-f ≤ 2*b-c := by constructor <;> linarith

theorem explicitBias (κ f t : ℚ) (hp : 0 < κ) (hf : f = κ/10)
    (ht : t ≤ κ/1000) :
    2*f + 2*t - κ < -κ/2 ∧ -f+45*t < -κ/20 := by constructor <;> linarith

theorem orderExample :
    (10 : ZMod 41)^5 = 1 ∧ (10 : ZMod 41)^4 ≠ 1 ∧ (2 : ZMod 41)^8=10 ∧
      (9 : ZMod 41)^2 = -1 ∧ (9 : ZMod 41)^8 = 1 := by decide +kernel


/-- The common part forces a single linear congruence on the short leg. -/
theorem commonEquation {K : Type} [CommRing K] (u x y a a' d j : K)
    (h : u*x=a) (h' : u*y=a') (hd : y=x+d*j) :
    (a'-a)*x=a*d*j := by
  linear_combination -x*h' + (x+d*j)*h + x*u*hd

theorem commonZeroCount (G U B : ℚ) (hg : 0 < G) (hu : 0 < U)
    (hb : 0 < B) (h : U ≤ G^2) :
    G^2*(1+B/U)*(U/G^2)/(G*B) ≤ 1/G+G/B := by
  field_simp
  linarith

theorem commonNonzero (r δ η s : ℚ) (hs : 0 < s)
    (he : 0 ≤ η) (hd : 0 ≤ δ) :
    let H := freqPower δ r η
    (-s)+2*s+(H-2*s)+(2*r-s) < fullCost 1 r δ := by
  dsimp [freqPower,fullCost]
  linarith

theorem averageDivisorPower (u t : ℚ) (hu : 0 ≤ u) (ht : t ≤ 1) :
    t*u-u ≤ 0 := by linarith [mul_le_mul_of_nonneg_right ht hu]

theorem oneFixedPrice (k r δ : ℚ) :
    fullCost k r δ+differencePower δ r 0 =
    (4*k+2)*r+(4*k-1)*δ := by
  unfold fullCost differencePower
  ring

theorem oneFixedTable (k t : ℚ) :
    endDen k t (cycleSlope k) + 2*t*(2*cycleSlope k-1) =
      2*((t*(4*k+2)+2)*cycleSlope k+t*(4*k-1)-1) := by
  unfold endDen
  ring

theorem fourSlotOpening (a v t θ : ℚ)
    (ha : 363/625 < a) (hv : v ≤ t) (ht : t ≤ 113/2000)
    (hθ : θ ≤ 563/20000+1/2) :
    262/625 < a-v ∧ (363/625 < a-v → θ < a-v) := by
  constructor
  · linarith
  · intro h; linarith

theorem averagedCrossing (k r δ : ℚ) (hk : 2 ≤ k) (hr : 0 < r)
    (hd : 0 ≤ δ) (he : 2*fullCost k r δ < basePower δ r) :
    2*fullCost 1 r δ < basePower δ r := by
  unfold fullCost basePower at *
  linarith [mul_nonneg (sub_nonneg.mpr hk) (add_nonneg hr.le hd)]

theorem cappedActivity (r A B z k : ℚ) (hr : z < r)
    (hk : (2*k-2)*z < B) (ha : B ≤ A) :
    (2*k-1)*z < min B A + r := by
  rw [min_eq_left ha]
  linarith

end FixedResidueHughes
