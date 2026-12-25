module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.ArParseval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Ar
noncomputable section
open scoped Classical
open Finset ArithmeticFunction

theorem log_ge {X : ℝ} (hX : 8 ≤ X) : 1 ≤ Real.log (3 * X) := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  linarith only [hX, Real.exp_one_lt_d9]

/-- Every nonunit prime power of interest divides one common power of q. -/
theorem bad_dvd {X : ℝ} {q n : ℕ} (hn : (n : ℝ) ≤ 2 * X)
    (hc : ¬ n.Coprime q) (hm : vonMangoldt n ≠ 0) : n ∣ q ^ ⌊2 * Real.log (3 * X)⌋₊ := by
  obtain ⟨p, j, hp, hj, rfl⟩ :=
    (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hm)
  rw [Nat.coprime_pow_left_iff hj, hp.coprime_iff_not_dvd] at hc
  refine dvd_trans (pow_dvd_pow_of_dvd (not_not.mp hc) j) (pow_dvd_pow q ?_)
  apply Nat.le_floor
  have h2p : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpl : (1:ℝ) / 2 ≤ Real.log p :=
    le_trans (by linarith only [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h2p)
  have hpj : (0:ℝ) < ((p ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos j)
  have hlog := Real.log_le_log hpj (show ((p ^ j : ℕ) : ℝ) ≤ 3 * X by linarith only [hn,hpj])
  rw [Nat.cast_pow, Real.log_pow] at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left hpl (Nat.cast_nonneg j)]

theorem bad_mass {X : ℝ} (hX : 8 ≤ X) {l r q : ℕ} [NeZero q]
    (hr : (r : ℝ) ≤ 2 * X) (hq : (q : ℝ) ≤ X) :
    (∑ n ∈ (Icc l r).filter (fun n => ¬ n.Coprime q), vonMangoldt n) ≤
      2 * Real.log (3 * X) ^ 2 := by
  let J := ⌊2 * Real.log (3 * X)⌋₊
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlog := log_ge hX
  calc
    _ ≤ ∑ n ∈ (q ^ J).divisors, vonMangoldt n := by
      rw [← sum_filter_ne_zero]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hn, hm⟩ := mem_filter.mp hn
      obtain ⟨hn, hc⟩ := mem_filter.mp hn
      exact Nat.mem_divisors.mpr ⟨bad_dvd ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hr) hc hm,
        pow_ne_zero J (NeZero.ne q)⟩
    _ = (J:ℝ) * Real.log q := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ 2 * Real.log (3 * X) * Real.log (3 * X) :=
      mul_le_mul (Nat.floor_le (by linarith)) (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg hq1) (by linarith)
    _ = _ := by ring

theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

def unitPart (q : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Coprime q then (vonMangoldt n : ℂ) * w n else 0

def unitSum (q l r : ℕ) (w : ℕ → ℂ) (a : ℕ) : ℂ :=
  (∑ n ∈ Icc l r, unitPart q w n * phase (n * ((a : ℝ) / q))) -
    centre q a * ∑ n ∈ Icc l r, w n

def allSum (q l r : ℕ) (w : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑ n ∈ Icc l r, ((vonMangoldt n : ℂ) * phase (n * ((a:ℝ)/q)) - centre q a) * w n

theorem bad_pointwise {X : ℝ} (hX : 8 ≤ X) {l r q : ℕ} [NeZero q]
    (hr : (r : ℝ) ≤ 2 * X) (hq : (q : ℝ) ≤ X)
    (w : ℕ → ℂ) (hw : ∀ n ∈ Icc l r, ‖w n‖ ≤ 16) (a : ℕ) :
    ‖allSum q l r w a - unitSum q l r w a‖ ≤ 32 * Real.log (3 * X) ^ 2 := by
  let B := (Icc l r).filter (fun n => ¬ n.Coprime q)
  let g (n : ℕ) := (vonMangoldt n : ℂ) * w n * phase (n * ((a:ℝ) / q))
  have he : allSum q l r w a - unitSum q l r w a = ∑ n ∈ B, g n := by
    unfold allSum unitSum B
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold unitPart g
    by_cases hc : n.Coprime q
    · rw [ite_eq_left hc, ite_eq_right (not_not.mpr hc)]
      ring
    · rw [ite_eq_right hc, ite_eq_left hc]
      ring
  rw [he]
  calc
    _ ≤ ∑ n ∈ B, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ B, vonMangoldt n * 16 := by
      refine sum_le_sum fun n hn => ?_
      unfold g
      rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (hw n (mem_filter.mp hn).1) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [bad_mass (l := l) hX hr hq]

theorem character_projection {q : ℕ} [NeZero q] (l r : ℕ) (w : ℕ → ℂ) :
    (∑ a ∈ range q, ‖unitSum q l r w a‖ ^ 2) =
      (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Icc l r, charCoeff χ n * w n‖ ^ 2 := by
  have hc (n : ℕ) (_ : n ∈ Icc l r) (h : unitPart q w n ≠ 0) : n.Coprime q := by
    by_contra h'
    simp [unitPart, h'] at h
  unfold unitSum
  rw [unit_energy q (Icc l r) (unitPart q w) _ hc]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime q
  · rw [unitPart, ite_eq_left h, charCoeff, sub_mul, mul_comm _ (χ ↑n), mul_assoc]
    split_ifs <;> rfl
  · have hu := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp h)
    rw [unitPart, ite_eq_right h, charCoeff, hu, sub_mul, zero_mul, zero_mul, zero_mul]
    split_ifs <;> rfl

theorem all_energy {X : ℝ} (hX : 8 ≤ X) {l r q : ℕ} [NeZero q]
    (hr : (r : ℝ) ≤ 2 * X) (hq : (q : ℝ) ≤ X)
    (w : ℕ → ℂ) (hw : ∀ n ∈ Icc l r, ‖w n‖ ≤ 16) :
    (∑ a ∈ range q, ‖allSum q l r w a‖ ^ 2) ≤
      2 * ((q : ℝ) / q.totient) * (∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Icc l r, charCoeff χ n * w n‖ ^ 2) +
      2048 * q * Real.log (3 * X) ^ 4 := by
  calc
    _ ≤ ∑ a ∈ range q, (2 * ‖unitSum q l r w a‖ ^ 2 + 2048 * Real.log (3 * X) ^ 4) := by
      refine sum_le_sum fun a _ => ?_
      have h := norm_le_norm_sub_add (allSum q l r w a) (unitSum q l r w a)
      have h' := h.trans (add_le_add_left (bad_pointwise hX hr hq w hw a) _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
      linarith only [sq_nonneg (32 * Real.log (3 * X) ^ 2 - ‖unitSum q l r w a‖)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, character_projection, sum_const, card_range, nsmul_eq_mul]
      ring

end
end GRHPillars.Ar
