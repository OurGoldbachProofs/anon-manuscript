import EffectiveCharacterSumsAndLinnik.ConductorInequalities

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

variable {q : ℕ}

theorem weighted_no_prime [NeZero q] {a : ZMod q} (ha : IsUnit a) (t : ℝ)
    (hn : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ t^2 → (p : ZMod q) ≠ a) :
    ∑ χ : DirichletCharacter ℂ q, χ (a⁻¹) * primeTest χ t = 0 := by
  unfold primeTest
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp
  have hb : (p : ℝ) ≤ t^2 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)).trans (Nat.floor_le (sq_nonneg _))
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  simp [(hn p hprime hb).symm]

theorem main_character {a : ZMod q} (ha : IsUnit a) (t : ℝ) :
    ∑ χ : DirichletCharacter ℂ q, χ (a⁻¹) * pole χ t = (t:ℂ)^2 := by
  classical
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [MulChar.one_apply (show IsUnit a⁻¹ from ⟨⟨_,a,ZMod.inv_mul_of_unit a ha,ZMod.mul_inv_of_unit a ha⟩,rfl⟩), one_mul]
    simp [pole]
  · intro χ _ hn
    simp [pole, hn]

theorem explicit_linnik [NeZero q] (h : PrimeSpectrum) (hq : 1000000 ≤ q)
    {a : ZMod q} (ha : IsUnit a) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      (p : ℝ) ≤ 16 * ((q.totient : ℝ) * Real.log q)^2 := by
  classical
  let t := 4 * (q.totient : ℝ) * Real.log q
  have hp : 0 < Real.log q := by linarith [log_cutoff (p := q) (by omega)]
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : 0 < t := by unfold t; positivity
  have hb (χ : DirichletCharacter ℂ q) :
      ‖χ (a⁻¹) * (primeTest χ t - pole χ t)‖ ≤ 3*t*Real.log q := by
    obtain ⟨B,Z,hB,hZ,hE⟩ := h q hq χ
    rw [norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    have h2 := norm_add_le (primeTest χ t - pole χ t - Z) Z
    rw [sub_add_cancel] at h2
    change ‖Z‖ ≤ 2*t*B at hZ
    change ‖primeTest χ t - pole χ t - Z‖ ≤ t*Real.log q at hE
    linarith only [h2, hE, hZ, mul_le_mul_of_nonneg_left hB ht.le]
  by_contra! he
  have hn (p : ℕ) (h1 : p.Prime) (h2 : (p : ℝ) ≤ t^2) : (p : ZMod q) ≠ a := by
    intro hh
    apply (he p h1 hh).not_ge
    unfold t at h2
    linarith only [h2]
  have u := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul
    (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ‖χ (a⁻¹) * (primeTest χ t - pole χ t)‖) _ (fun χ _ => hb χ))
  simp only [mul_sub, Finset.sum_sub_distrib, weighted_no_prime ha t hn, main_character ha,
    zero_sub, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Finset.card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    nsmul_eq_mul] at u
  have v : 4 * (q.totient : ℝ) * Real.log q = t := rfl
  linarith only [u, mul_pos ht ht, congrArg (fun x : ℝ => x*t) v]

end EffectiveCharacterSumsAndLinnik
