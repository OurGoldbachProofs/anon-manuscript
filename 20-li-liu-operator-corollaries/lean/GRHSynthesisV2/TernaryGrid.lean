module

/- Adapted from GRHSynthesis.TernaryGrid and GRHCanon.TernaryGrid (Apache-2.0).
   Pointwise use of the identity in GRHDeep.BinaryTaper and of
   GRHPillars.ArTail.character_projection (Apache-2.0), without differentiating
   the polynomial or taking a supremum over new cuts. -/
public import GRHSynthesisV2.TernaryProfile
public import GRHCanon.TernaryGrid

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted MeasureTheory
open scoped Classical
open GRHCanon.Ternary (arc_point rate_square slope_square taper_square error_integrable_on)

variable {N q : ℕ} {β Δ T : ℝ}

section
open Set

lemma three_sq (x y z : ℂ) :
    ‖x-y-z‖^2 ≤ 12/5*‖x‖^2 + 6*‖y‖^2 + 12/5*‖z‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le x y) _)) 2).trans ?_
  linarith only [sq_nonneg (2*‖x‖-5*‖y‖),sq_nonneg (5*‖y‖-2*‖z‖),sq_nonneg (‖z‖-‖x‖)]

theorem char_value (hg : PrimitiveGRH) (hN : 10^8 ≤ N) (hL : 61 ≤ L (3*N))
    [NeZero q] (χ : DirichletCharacter ℂ q)
    (hT : 11 ≤ T) (htu : 10^8*T ≤ 3*N) (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * (3*N))
    (hβ : |β| ≤ T/(44*N)) :
    ‖weightedPoly N (taper N) (charCoeff χ) β‖^2 ≤ 36/25 * L (3*N)^4 * N * T := by
  have hn : (10:ℝ)^8 ≤ N := by exact_mod_cast hN
  have ht : 0 < T := by linarith
  have hx : 8 ≤ 3*(N:ℝ) := by linarith
  obtain ⟨G,D,hd,hc,hl,hh⟩ := profile hg χ (by linarith) hL hT htu htq
  have p := base_taper (show 16 ≤ N by omega)
  have ha : 3*(N:ℝ)/8 ≤ N := by linarith
  have hb : 6*(N:ℝ) ≤ 2*(3*N) := by linarith
  have hpos : Icc (N:ℝ) (6*N) ⊆ Ioi 0 := fun _ h => (by linarith : (0:ℝ) < N).trans_le h.1
  have hG : ContinuousOn G (Ioi 0) := fun x h => (hd x h).continuousAt.continuousWithinAt
  have hD := (hc.mono (left_pos hx)).norm.pow 2
  have hs := hD.integrableOn_Icc.mono_set (μ := volume) Ioc_subset_Icc_self
  have he := error_integrable_on (charCoeff χ) (by linarith) (hG.mono (left_pos hx))
  have hhi := (restrict_energy (f := cumul (charCoeff χ)-G) he ha hb).trans hh
  have hlo := (restrict_energy (f := D) hs ha hb).trans hl
  have hi := (cumul_int (charCoeff χ) (Nat.cast_nonneg N)).sub
    ((hG.mono hpos).integrableOn_Icc (μ := volume))
  have sub := Ioc_subset_Ioc ha hb
  have e₀ := arc_point β p.continuous (taper_square (by omega : 16 ≤ N))
    (hc.mono hpos).integrableOn_Icc (hs.mono_set sub) hlo
  have e₁ := arc_point β p.cont (slope_square (by omega : 16 ≤ N)) hi (he.mono_set sub) hhi
  have e₂ := arc_point β p.continuous (taper_square (by omega : 16 ≤ N)) hi (he.mono_set sub) hhi
  rw [tapered_sum p _ (fun x h => hd x (hpos h)) (hc.mono hpos)]
  refine (three_sq _ _ _).trans ?_
  rw [norm_mul, mul_pow]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left e₀ (by norm_num : (0:ℝ) ≤ 12/5))
    (mul_le_mul_of_nonneg_left e₁ (by norm_num : (0:ℝ) ≤ 6)))
    (mul_le_mul_of_nonneg_left (mul_le_mul (rate_square hβ) e₂ (sq_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 12/5))).trans ?_
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) hT 2
  have hm : (0:ℝ) < N := by linarith
  field_simp
  rw [mul_comm (N:ℝ) 3]
  linarith only [h2, mul_le_mul_of_nonneg_left h2 (show 0 ≤ L (3*N)^4 by positivity),
    show 0 ≤ L (3*N)^4 by positivity]

end

open Finset GRHPillars.Ar
theorem grid (hg : PrimitiveGRH) (hN : 10^8 ≤ N) (hL : 61 ≤ L (3*N))
    [NeZero q] (hq : (q:ℝ)^2 ≤ 3*(3*N))
    (hT : 11 ≤ T) (htu : 10^8*T ≤ 3*N) (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * (3*N))
    (hβ : |β| ≤ T/(44*N)) :
    (∑ a ∈ range q, ‖GRHDeep.Weighted.grid N q a (taper N) β‖^2) ≤
      73/50 * L (3*N)^4 * N * T * q := by
  have hn : (10:ℝ)^8 ≤ N := by exact_mod_cast hN
  have ht : 0 < T := by linarith
  have hφ : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  let w := fun n : ℕ => taper N n * phase (n*β)
  have hw (n : ℕ) (h : n ∈ Icc N (6*N)) : ‖w n‖ ≤ 16 := by
    unfold w
    rw [norm_mul, norm_phase, mul_one]
    exact (base_taper (show 16 ≤ N by omega)).bound n
      ⟨by exact_mod_cast (mem_Icc.mp h).1, by exact_mod_cast (mem_Icc.mp h).2⟩
  have hq' : (q:ℝ) ≤ 3*N := by
    nlinarith only [hn,hq,sq_nonneg ((q:ℝ)-2)]
  have hp (a : ℕ) : ‖allSum q N (6*N) w a‖^2 ≤
      101/100 * ‖unitSum q N (6*N) w a‖^2 + 103424 * L (3*N)^4 := by
    have h := norm_le_norm_sub_add (allSum q N (6*N) w a) (unitSum q N (6*N) w a)
    have h' := h.trans (add_le_add_left (bad_pointwise (by linarith : 8 ≤ 3*(N:ℝ))
      (by push_cast; linarith) hq' w hw a) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
    unfold L
    linarith only [sq_nonneg (3200 * Real.log (3 * (3*(N:ℝ)))^2 - ‖unitSum q N (6*N) w a‖)]
  refine (sum_le_sum (s := range q) fun a _ => hp a).trans ?_
  rw [sum_add_distrib,← mul_sum, Ar.character_projection, sum_const, card_range, nsmul_eq_mul]
  have hsum := sum_le_sum (s := univ)
    (fun χ _ => char_value hg hN hL χ hT htu htq hβ)
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hsum
  rw [← mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 101/100*((q:ℝ)/q.totient) by positivity)) (le_refl _)).trans ?_
  rw [← mul_assoc, mul_assoc (101/100) ((q:ℝ) / q.totient), div_mul_cancel₀ _ hφ]
  have ht' : 11*10^8 ≤ (N:ℝ) * T := by nlinarith only [hn,hT]
  linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ L (3*N)^4*q by positivity),
    show 0 ≤ L (3*N)^4*q by positivity]

end
end GRHSynthesisV2.Ternary
