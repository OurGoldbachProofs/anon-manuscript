import EffectiveCharacterSumsAndLinnik.GRHLinnik

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

variable {q : ℕ} [NeZero q]

theorem power_projection {a : ZMod q} (ha : IsUnit a) (t : ℝ)
    (hn : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ t^2 → (n : ZMod q) ≠ a) :
    ∑ χ : DirichletCharacter ℂ q, χ (a⁻¹) * weightedTest χ t =
    (q.totient:ℂ) * secondaryPowers a t := by
  unfold weightedTest secondaryPowers
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n h
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  by_cases he : a = n
  · have hp : ¬n.Prime := fun hp => hn n hp
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp h).2).trans (Nat.floor_le (sq_nonneg _))) he.symm
    simp [he,hp]
  · simp [he]

theorem weighted_deficit {a : ZMod q} (ha : IsUnit a) (t : ℝ)
    (hn : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ t^2 → (n : ZMod q) ≠ a) :
    ‖(q.totient:ℂ) * secondaryPowers a t - (t:ℂ)^2‖ ≤
      ‖weightedTest (1 : DirichletCharacter ℂ q) t - (t:ℂ)^2‖ + spectralBudget q t := by
  classical
  rw [← power_projection ha t hn, ← main_character ha t, ← Finset.sum_sub_distrib]
  let f := fun χ : DirichletCharacter ℂ q =>
    if χ = 1 then ‖weightedTest χ t - (t:ℂ)^2‖ else 0
  have h1 : (∑ χ, f χ) = ‖weightedTest (1 : DirichletCharacter ℂ q) t - (t:ℂ)^2‖ := by
    simp [f]
  rw [main_character ha t, ← h1, spectralBudget, ← Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χ _
  rw [← mul_sub, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  by_cases h : χ = 1 <;> simp [f, pole, h]

theorem linnik_unit (h : CosetEstimates) (hq : 68719476736 ≤ q) {a : ZMod q} (ha : IsUnit a) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      (p : ℝ) ≤ ((q.totient : ℝ) * Real.log q)^2 := by
  let t := (q.totient:ℝ) * Real.log q
  obtain ⟨hH,hp,hs,hw⟩ := h q hq
  have hl : 8 ≤ Real.log q := log_cutoff (by omega)
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : 0 < t := mul_pos hφ (by linarith)
  by_contra! he
  have hn (p : ℕ) (h1 : p.Prime) (h2 : (p : ℝ) ≤ t^2) : (p : ZMod q) ≠ a :=
    fun e => (he p h1 e).not_ge h2
  have d := (weighted_deficit ha t hn).trans (add_le_add hp hs)
  have b := norm_sub_le ((q.totient:ℂ)*secondaryPowers a t)
    ((q.totient:ℂ)*secondaryPowers a t - (t:ℂ)^2)
  rw [sub_sub_cancel, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul,
    Complex.norm_natCast] at b
  have w := b.trans (add_le_add (mul_le_mul_of_nonneg_left (hw a ha) hφ.le) d)
  have v : 2+25*Real.log q + 1 < (q.totient:ℝ)/2 := by linarith only [hl,hH]
  change t^2 ≤ (q.totient:ℝ)*(t/2) + (t+t*(t-q.totient+2+25*Real.log q)) at w
  linarith only [w, mul_lt_mul_of_pos_left v ht]

end EffectiveCharacterSumsAndLinnik
