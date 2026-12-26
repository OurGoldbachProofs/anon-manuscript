import TwistCompatibility.Elliptic.Analytic.DirichletGRH

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

theorem power_error {X : ℝ} {n : ℕ} (hx : 2 ≤ X) (hn : 1 ≤ n) :
    2 * Real.sqrt (2 * X) * Real.log (2 * X) ≤ 8 * scale n X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 ≤ X := by linarith
  have hl : 1 / 2 ≤ Real.log (2 * n * X) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by nlinarith))
    linarith [Real.log_two_gt_d9]
  have ht : Real.log (2 * X) ≤ Real.log (2 * n * X) := Real.log_le_log (by linarith) (by nlinarith)
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [Real.sqrt_mul (by norm_num)]
  calc
    _ ≤ 2 * (2 * Real.sqrt X) * (2 * Real.log (2 * n * X) ^ 2) := by
      apply mul_le_mul _ _ (Real.log_nonneg (by linarith)) (by positivity)
      · gcongr
      · nlinarith
    _ = _ := by unfold scale; ring

/-- Conversion from a uniform von Mangoldt estimate on the same interval.
The extra eight is independent of the support and of all character choices. -/
theorem grh_of_vonMangoldt {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ (χ : DirichletCharacter ℂ n) (X : ℝ), 2 ≤ X →
      ‖(∑ q ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, χ q * ArithmeticFunction.vonMangoldt q) -
        (if χ = 1 then (X : ℂ) else 0)‖ ≤ C * scale n X) :
    DirichletCharSumGRH (C + 8) := by
  refine ⟨by linarith, ?_⟩
  intro n hn χ X hx
  let Y := ∑ q ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, χ q * ArithmeticFunction.vonMangoldt q
  rw [← dist_eq_norm]
  apply le_trans (dist_triangle _ Y _)
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, add_mul, add_comm (C * _)]
  exact add_le_add ((remove_powers (f := fun q => χ q) hx
    (fun q => χ.norm_le_one q)).trans (power_error hx hn)) (h n hn χ X hx)

/-- A common bound for both cuts in the difference of prefix sums. -/
theorem prefix_scale {q : ℕ} {X y : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ X)
    (hxy : X ≤ y) (hy : y ≤ 2 * X) :
    1 / 4 ≤ scale q X ∧
    Real.sqrt y * Real.log (3 * q * y) ^ 2 ≤ 8 * scale q X := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hu : 4 ≤ 2 * q * X := by nlinarith
  have hv : 1 ≤ 3 * q * y := by nlinarith
  have hl : 1 / 2 ≤ Real.log (2 * q * X) :=
    le_trans (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  constructor
  · have hs : 1 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
    unfold scale
    exact le_trans (by norm_num : (1:ℝ) / 4 ≤ 1 * (1 / 2) ^ 2)
      (mul_le_mul hs (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num) (by positivity))
  have hs : Real.sqrt y ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hX.le]
    exact ⟨by positivity, by linarith⟩
  have hl' : Real.log (3 * q * y) ≤ 2 * Real.log (2 * q * X) := by
    rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Real.log_pow]
    apply Real.log_le_log (by linarith)
    norm_num
    have ha := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 3 * (q : ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2 * (q : ℝ) * X)]
  exact (mul_le_mul hs (pow_le_pow_left₀ (Real.log_nonneg hv) hl' 2)
    (sq_nonneg _) (by positivity)).trans (by unfold scale; right; ring)

/-- A direct adapter for a uniform theta estimate with real cutoffs starting
at four. The smaller lower cutoffs are handled by a finite bound. -/
theorem grh_of_theta_character {D : ℝ} (hd : 0 ≤ D)
    (theta : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ), 4 ≤ y →
      ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, χ p * (Real.log p : ℂ)) -
        (if χ = 1 then (1 : ℂ) else 0) * y‖ ≤ D * Real.sqrt y * Real.log (3 * q * y)^2) :
    DirichletCharSumGRH (16 * (D + 10)) := by
  refine ⟨by positivity, ?_⟩
  intro q hq χ X hx
  let : NeZero q := ⟨by omega⟩
  let F := fun y : ℝ => (∑ p ∈ Nat.primesLE ⌊y⌋₊, χ p * (Real.log p : ℂ)) -
    (if χ = 1 then (1 : ℂ) else 0) * y
  have bound (y : ℝ) (hxy : X ≤ y) (hy : y ≤ 2 * X) :
      ‖F y‖ ≤ 8 * (D + 10) * scale q X := by
    obtain ⟨hs, hb⟩ := prefix_scale hq hx hxy hy
    by_cases h : 4 ≤ y
    · apply (theta q χ y h).trans
      rw [mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hb hd]
    have lo : 0 ≤ y := by linarith
    have hc : (Nat.primesLE ⌊y⌋₊).card ≤ 4 := by
      have ht : ⌊y⌋₊ < 4 := (Nat.floor_lt lo).mpr (by norm_num; linarith)
      exact (card_le_card (Nat.primesLE_mono (show ⌊y⌋₊ ≤ 3 by omega))).trans (by decide)
    have hp : ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, χ p * (Real.log p : ℂ)‖ ≤ 16 := by
      apply (norm_sum_le _ _).trans
      apply (sum_le_card_nsmul _ _ 4 ?_).trans
      · rw [nsmul_eq_mul]
        linarith [show ((Nat.primesLE ⌊y⌋₊).card : ℝ) ≤ 4 by exact_mod_cast hc]
      intro p hp
      obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1)]
      apply (mul_le_of_le_one_left (Real.log_nonneg hp1) (χ.norm_le_one _)).trans
      exact (Real.log_le_self (by positivity)).trans
        ((Nat.le_floor_iff lo).mp hle |>.trans (not_le.mp h).le)
    have hm : ‖(if χ = 1 then (1 : ℂ) else 0) * y‖ ≤ 4 := by
      split <;> simp [Real.norm_of_nonneg lo, (not_le.mp h).le]
    apply (norm_sub_le _ _).trans
    nlinarith [mul_nonneg hd (scale_nonneg q X)]
  have hw : window X = Nat.primesLE ⌊2 * X⌋₊ \ Nat.primesLE ⌊X⌋₊ := by
    ext p
    simp only [window, mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    rw [← not_le]
    tauto
  have he : testSum X (fun n => χ n) - (if χ = 1 then (X : ℂ) else 0) =
      F (2 * X) - F X := by
    have sub := Nat.primesLE_mono (Nat.floor_mono (show X ≤ 2 * X by linarith))
    unfold testSum F
    rw [hw, sum_sdiff_eq_sub sub]
    push_cast
    split <;> ring
  have final : ‖F (2 * X) - F X‖ ≤ 16 * (D + 10) * scale q X :=
    (norm_sub_le _ _).trans ((add_le_add (bound _ (by linarith) le_rfl)
      (bound _ le_rfl (by linarith))).trans (by right; ring))
  rw [← he] at final
  by_cases h : χ = 1
  · simpa only [ite_eq_left h] using final
  simpa only [ite_eq_right h] using final

end TwistCompatibility.Elliptic.Analytic
