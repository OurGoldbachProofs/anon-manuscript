import Mathlib
import EffectiveHallPillaiAndIntegralCurves.WeightedGaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.PillaiBounds

local notation "ℒ" => RadicalDescent.L

theorem invBound {m r : ℕ} (hr : 0 < r) (h : r ≤ m) :
    (m:ℝ)⁻¹ ≤ (r:ℝ)⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < r)
    (by exact_mod_cast h : (r:ℝ) ≤ m)

theorem uniformMargin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hex : m ≠ 2 ∨ n ≠ 2) : 1/12 ≤ 1-(m:ℝ)⁻¹-(n:ℝ)⁻¹-1/12 := by
  rcases hex with h | h
  · have a := invBound (show 0 < 3 by decide) (show 3 ≤ m by omega)
    have b := invBound (show 0 < 2 by decide) hn
    norm_num at a b
    linarith
  · have a := invBound (show 0 < 3 by decide) (show 3 ≤ n by omega)
    have b := invBound (show 0 < 2 by decide) hm
    norm_num at a b
    linarith

theorem fromLog {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : ℒ x ≤ ℒ y) : x ≤ y := by
  have h' := (Real.log_le_log_iff (by positivity : (0:ℝ) < x)
    (by positivity : (0:ℝ) < y)).mp h
  exact_mod_cast h'

noncomputable def box (d : ℕ) : ℕ := (Interfaces.threshold (1/12) * d)^12

theorem height (abc : Interfaces.EffectiveABC)
    {x y m n d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hex : m ≠ 2 ∨ n ≠ 2) (hd : 0 < d) (hs : x^m+d=y^n ∨ y^n+d=x^m) :
    max (x^m) (y^n) ≤ box d := by
  have a : 0 < x := by omega
  have b : 0 < y := by omega
  have H : 0 < max (x^m) (y^n) := lt_of_lt_of_le (Nat.pow_pos a) (le_max_left _ _)
  have r := WeightedGaps.weighted abc (show (0:ℝ) < 1/12 by norm_num)
    (show 0 < 1 by decide) (show 0 < 1 by decide) a b (show 0 < m by omega)
    (show 0 < n by omega) hd (by simpa only [one_mul] using
      (hs.imp_right (fun h => Or.inl (b := max (x^m) (y^n) ≤ d) h)))
  simp only [one_mul, show ℒ 1 = 0 by simp [RadicalDescent.L], add_zero] at r
  have ht : 0 < Interfaces.threshold (1/12) := Interfaces.towerPos 5 _
  unfold box
  apply fromLog H (by positivity)
  rw [RadicalDescent.power, RadicalDescent.product ht hd]
  push_cast
  have hl := mul_le_mul_of_nonneg_right (uniformMargin hm hn hex)
    (RadicalDescent.nonneg (max (x^m) (y^n)))
  linarith [RadicalDescent.nonneg (x.gcd y)]

theorem coordinates {a m H : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (h : a^m ≤ H) :
    a ≤ H ∧ m ≤ Nat.log 2 H := by
  exact ⟨(Nat.le_pow (by omega : 0 < m)).trans h,
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left ha m).trans h)⟩

theorem enumeration (abc : Interfaces.EffectiveABC)
    {x y m n d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hex : m ≠ 2 ∨ n ≠ 2) (hd : 0 < d) (hs : x^m+d=y^n ∨ y^n+d=x^m) :
    (x ≤ box d ∧ m ≤ Nat.log 2 (box d)) ∧ (y ≤ box d ∧ n ≤ Nat.log 2 (box d)) := by
  obtain ⟨hu,hv⟩ := max_le_iff.mp (height abc hx hy hm hn hex hd hs)
  exact ⟨coordinates hx hm hu, coordinates hy hn hv⟩

theorem factorization (x y : ℤ) : x^2-y^2 = (x-y)*(x+y) := by ring

theorem positiveSquareCost {x y : ℕ} (h : y < x) : x ≤ x^2-y^2 := by
  have h' : (y+1)*x ≤ x*x := Nat.mul_le_mul_right x h
  apply Nat.le_sub_of_add_le
  nlinarith [Nat.mul_le_mul_left y h.le]

end EffectiveHallPillaiAndIntegralCurves.PillaiBounds

#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.invBound
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.uniformMargin
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.fromLog
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.height
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.coordinates
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.enumeration
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.factorization
#print axioms EffectiveHallPillaiAndIntegralCurves.PillaiBounds.positiveSquareCost
