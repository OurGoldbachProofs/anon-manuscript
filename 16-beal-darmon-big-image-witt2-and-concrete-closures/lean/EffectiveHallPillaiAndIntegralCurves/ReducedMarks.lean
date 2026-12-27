import Mathlib
import EffectiveHallPillaiAndIntegralCurves.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.ReducedMarks

variable {X F V Z : Type*} {P : Interfaces.VojtaData X F V Z}

/-- When the two heights are identical the exceptional input is needed
only for the one finite set specified by the algorithm. -/
theorem markedLineCut (A : Interfaces.EffectiveTruncatedVojta P) (t : ℚ) (ht : 0 < t)
    (x : X) (hd : P.relativeDegree (P.fieldOf x) ≤ 1)
    (hp : P.logCanonical x = P.bigHeight x) {C : ℝ}
    (hc : ((A.choose 1 t).2:ℝ) ≤ C)
    (he : x ∈ P.locus (A.choose 1 t).1 →
       (1-(t:ℝ))*P.bigHeight x ≤ Interfaces.localCost P x + C) :
    (1-(t:ℝ))*P.bigHeight x ≤ Interfaces.localCost P x + C := by
  by_cases h : x ∈ P.locus (A.choose 1 t).1
  · exact he h
  have u := (A.correct 1 t le_rfl ht).2.2.2 x hd h
  rw [hp, Int.cast_natCast] at u
  linarith

/-- Fixed projection with an auxiliary reduced divisor of complementary degree. -/
theorem pullback {d r t Xh H N G C L : ℝ} (ht : t ≤ 1) (hx : 0 ≤ Xh)
    (loss : t*d ≤ 1/4) (f : d*Xh-L ≤ H) (three : (1-t)*H ≤ N+C)
    (extra : N ≤ G+(d+2-r)*Xh) (hL : 0 ≤ L) (ht' : 0 ≤ t) :
    (r-2-1/4)*Xh ≤ G+C+L := by
  linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right loss hx, mul_nonneg ht' hL]

theorem rootCeiling {d H W U V : ℝ} (hd : 3 ≤ d) (hH : 0 ≤ H)
    (mark : (d+1-2-1/4)*H ≤ W+U) (even : 2*W ≤ d*H+V) :
    H ≤ 4*U+2*V := by
  linarith [mul_le_mul_of_nonneg_right hd hH]

theorem branchCeiling {b H W U V : ℝ} (hb : 6 ≤ b) (hH : 0 ≤ H)
    (mark : (b-2-1/4)*H ≤ W+U) (even : 2*W ≤ b*H+V) :
    3*H ≤ 4*U+2*V := by
  linarith [mul_le_mul_of_nonneg_right hb hH]

theorem mahler {d H U : ℝ} (hd : 3 ≤ d) (hH : 0 ≤ H)
    (mark : (d-2-1/4)*H ≤ U) : 3*H ≤ 4*U := by
  linarith [mul_le_mul_of_nonneg_right hd hH]

theorem commonFactor (a b g u : ℕ) (d : ℕ) (hd : 0 < d)
    (h : u = g^d * a) (hb : b ∣ g) : b ∣ u := by
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_pow hb hd.ne') _

theorem splitCollision {R : Type*} [CommRing R] (x y a b : R)
    (ha : x-a*y=0) (hb : x-b*y=0) : (a-b)*y=0 := by
  linear_combination hb-ha

theorem oddDenominator {s t : ℕ} (h : 2*t = 3*s) :
    ∃ w : ℕ, s=2*w ∧ t=3*w := by
  refine ⟨s/2, ?_⟩
  omega

theorem shortModel {x y w A B : ℚ} (hw : w ≠ 0) :
    (y/w^3)^2 = (x/w^2)^3 + A*(x/w^2) + B ↔
      y^2 = x^3 + A*x*w^4 + B*w^6 := by
  field_simp

end EffectiveHallPillaiAndIntegralCurves.ReducedMarks

#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.markedLineCut
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.pullback
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.rootCeiling
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.branchCeiling
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.mahler
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.commonFactor
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.splitCollision
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.oddDenominator
#print axioms EffectiveHallPillaiAndIntegralCurves.ReducedMarks.shortModel
