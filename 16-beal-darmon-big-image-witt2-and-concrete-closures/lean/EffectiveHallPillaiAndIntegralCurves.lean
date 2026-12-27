import Mathlib
import EffectiveHallPillaiAndIntegralCurves.Interfaces
import EffectiveHallPillaiAndIntegralCurves.RadicalDescent
import EffectiveHallPillaiAndIntegralCurves.WeightedGaps
import EffectiveHallPillaiAndIntegralCurves.PillaiBounds
import EffectiveHallPillaiAndIntegralCurves.MordellSupport
import EffectiveHallPillaiAndIntegralCurves.DanilovOrbits
import EffectiveHallPillaiAndIntegralCurves.ProgressionNorms
import EffectiveHallPillaiAndIntegralCurves.BelyiDefect
import EffectiveHallPillaiAndIntegralCurves.ReducedMarks
import EffectiveHallPillaiAndIntegralCurves.TupleDescent
import EffectiveHallPillaiAndIntegralCurves.ProductEstimates
import EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights
import EffectiveHallPillaiAndIntegralCurves.EndpointCovers
import EffectiveHallPillaiAndIntegralCurves.WoodsIntervals
import EffectiveHallPillaiAndIntegralCurves.TripleProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves

/-- A signed power gap with an explicit gain from the common base divisor. -/
theorem powerGap (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {A B x y : ℤ} {m n : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 0 < m) (hn : 0 < n) (hd : A*x^m ≠ B*y^n) :
    (max (A*x^m).natAbs (B*y^n).natAbs : ℕ) ^ (1-(m:ℝ)⁻¹-(n:ℝ)⁻¹-e) *
      (x.natAbs.gcd y.natAbs : ℝ) / ((Interfaces.threshold e:ℝ)*A.natAbs*B.natAbs)
      ≤ (A*x^m-B*y^n).natAbs := by
  have a := Int.natAbs_pos.mpr hA
  have b := Int.natAbs_pos.mpr hB
  have u := Int.natAbs_pos.mpr (mul_ne_zero hA (pow_ne_zero m hx))
  have g := Nat.gcd_pos_of_pos_left y.natAbs (Int.natAbs_pos.mpr hx)
  have t : 0 < Interfaces.threshold e := Interfaces.towerPos 5 _
  have d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hd)
  have h : 0 < max (A*x^m).natAbs (B*y^n).natAbs := lt_of_lt_of_le u (le_max_left _ _)
  rw [div_le_iff₀ (by positivity), mul_comm ((A*x^m-B*y^n).natAbs : ℝ)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  exact WeightedGaps.integerGap abc he hA hB hx hy hm hn hd

theorem hall (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {A B x y : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : A*x^3 ≠ B*y^2) :
    (max (A*x^3).natAbs (B*y^2).natAbs : ℕ) ^ ((1:ℝ)/6-e) *
      (x.natAbs.gcd y.natAbs : ℝ) / ((Interfaces.threshold e:ℝ)*A.natAbs*B.natAbs)
      ≤ (A*x^3-B*y^2).natAbs := by
  have gap := powerGap abc he hA hB hx hy (by decide : 0 < 3) (by decide : 0 < 2) hd
  rwa [show (1:ℝ)-(↑(3:ℕ):ℝ)⁻¹-(↑(2:ℕ):ℝ)⁻¹-e = 1/6-e by push_cast; ring] at gap

theorem mordellBox (abc : Interfaces.EffectiveABC) {u v k w S : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (hw : 0 < w) (hS : 0 < S)
    (cop : u.Coprime w)
    (hs : u^3+v^2=k*w^6 ∨ u^3+k*w^6=v^2 ∨ v^2+k*w^6=u^3)
    (h : ∀ p : ℕ, p.Prime → p ∣ w → p ∣ S) :
    max (max (u^3) (v^2)) (k*w^6) ≤ MordellSupport.mordellLimit k (Interfaces.rad k*S) := by
  have hd := MordellSupport.divisor (cop.pow_left 3) hs
  have hq := Nat.mul_pos (Interfaces.radPos k) hS
  apply (MordellSupport.ceiling abc hu hv hk hw hq hs ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hk hd)) 12)
  · intro p pr hp
    rcases hp with h₁ | h₂
    · apply dvd_mul_of_dvd_left
      exact pr.dvd_of_dvd_pow (h₁.trans (Nat.dvd_prod_primeFactors_pow_self hk.ne'))
    · exact dvd_mul_of_dvd_right (h p pr h₂) _

end EffectiveHallPillaiAndIntegralCurves

#print axioms EffectiveHallPillaiAndIntegralCurves.powerGap
#print axioms EffectiveHallPillaiAndIntegralCurves.hall
#print axioms EffectiveHallPillaiAndIntegralCurves.mordellBox
