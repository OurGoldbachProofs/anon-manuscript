module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Statements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset ArithmeticFunction
open scoped Classical

/-- A unit residue selects the desired progression and removes the constant term
of exactly one character. This includes the unique residue modulo one. -/
theorem character_projection {q c : ℕ} [NeZero q] (hc : c.Coprime q) (x : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ *
      ∑ n ∈ Icc 1 x, charCoeff χ n) =
      (q.totient : ℂ) * ((progressionMass q c x : ℂ) - x / q.totient) := by
  have hu := (ZMod.isUnit_iff_coprime c q).mpr hc
  have hv : IsUnit (c : ZMod q)⁻¹ := by
    obtain ⟨u, h⟩ := hu
    rw [← h, ZMod.inv_coe_unit]
    exact u⁻¹.isUnit
  have H (n : ℕ) :
      (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * charCoeff χ n) =
        (q.totient : ℂ) * (if n % q = c % q then (vonMangoldt n : ℂ) else 0) - 1 := by
    simp only [charCoeff, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    simp [ZMod.natCast_eq_natCast_iff', mul_ite, ite_mul, MulChar.one_apply hv, eq_comm (a := c % q)]
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [H]
  rw [sum_sub_distrib, ← mul_sum, mul_sub, mul_div_cancel₀ _ hφ]
  simp [progressionMass, sum_filter, Nat.card_Icc, apply_ite Complex.ofReal]

/-- A single uniform scale covers every endpoint from zero through N. -/
theorem psi_ap_uniform {D : ℝ} (h : CharacterBound D)
    (N q c x : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) (hc : c.Coprime q)
    (hx : x ≤ N) :
    |progressionMass q c x - (x : ℝ) / q.totient| ≤
      D * Real.sqrt N * Real.log (3 * (N : ℝ)) ^ 2 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply le_of_mul_le_mul_left _ hφ
  have H := (norm_sum_le univ (fun χ : DirichletCharacter ℂ q =>
    χ (c : ZMod q)⁻¹ * ∑ n ∈ Icc 1 x, charCoeff χ n)).trans (sum_le_card_nsmul _ _
    (D * Real.sqrt N * Real.log (3 * (N : ℝ)) ^ 2)
    (fun χ _ => (norm_mul_le (χ (c : ZMod q)⁻¹) (∑ n ∈ Icc 1 x, charCoeff χ n)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h N q x hN hqN hx χ))))
  rw [character_projection hc, norm_mul, Complex.norm_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, card_univ,
    Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    nsmul_eq_mul] at H
  exact H

theorem psi_ap {D : ℝ} (h : CharacterBound D) (x q c : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x) (hc : c.Coprime q) :
    |progressionMass q c x - (x : ℝ) / q.totient| ≤
      D * Real.sqrt x * Real.log (3 * (x : ℝ)) ^ 2 :=
  psi_ap_uniform h x q c x hx hq hqx hc le_rfl

theorem one_lt_log_four : 1 < Real.log 4 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x :=
  one_lt_log_four.le.trans (Real.log_le_log (by norm_num) hx)

theorem log_three_mul_le {x : ℝ} (hx : 4 ≤ x) : Real.log (3 * x) ≤ 2 * Real.log x := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (show (0 : ℝ) < 3 by norm_num) (show 3 ≤ x by linarith)]

theorem psi_ap_interval {D : ℝ} (h : CharacterBound D) (hd : 0 < D)
    (N q c l u : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hc : Nat.Coprime c q) (hlu : l ≤ u) (hu : u ≤ N) :
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ (8 * D) * Real.sqrt N * (Real.log N)^2 := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  rw [sub_div, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add
    (psi_ap_uniform h N q c u hN hq hqN hc hu)
    (psi_ap_uniform h N q c l hN hq hqN hc (hlu.trans hu))).trans ?_)
  calc
    _ = 2 * D * Real.sqrt N * Real.log (3 * (N : ℝ)) ^ 2 := by ring
    _ ≤ 2 * D * Real.sqrt N * (2 * Real.log N) ^ 2 := by
      have : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
      gcongr
      exact log_three_mul_le hNr
    _ = _ := by ring

end
end GRHPillars
