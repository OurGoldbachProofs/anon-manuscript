import EffectiveCharacterSumsAndLinnik.PaleyDiscriminants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

theorem forcing_log (n : ℕ) : Real.log (forcingModulus n) ≤ 3*((n:ℝ)+1) := by
  have hp : 0 < (forcingModulus n : ℝ) := Nat.cast_pos.mpr (forcing_positive _)
  have hu : (forcingModulus n : ℝ) ≤ 8 * ((2:ℝ)^2)^n := by
    exact_mod_cast (Nat.mul_le_mul_left 8 (primorial_le_four_pow n))
  have hl := Real.log_le_log hp hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
    show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at hl
  push_cast at hl
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [hl, Real.log_two_lt_d9, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn, hn]

theorem progression_size {p m : ℕ} (hp : p.Prime) (hm : 1000000 ≤ m)
    (he : (p:ℝ) ≤ 16 * ((m.totient : ℝ) * Real.log m)^2) :
    Real.log p ≤ 5 * Real.log m := by
  have h : 8 ≤ Real.log m := log_cutoff (by omega)
  have h1 : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by omega)
  have hm0 : (0:ℝ) < m := by linarith
  have hφ : (m.totient:ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have u : (m.totient:ℝ) * Real.log m ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hφ (by linarith [Real.log_le_sub_one_of_pos hm0]) (by linarith) hm0.le
  have v : (p:ℝ) ≤ (m:ℝ)^5 := calc
    _ ≤ _ := he
    _ ≤ (m:ℝ)*((m:ℝ)^2)^2 :=
      mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) u 2)
        (sq_nonneg _) hm0.le
    _ = _ := by ring
  simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr hp.pos) v

theorem paley_family (h : PrimeSpectrum) (n : ℕ) (hn : 125000 ≤ n) :
    ∃ q > n, ∃ _hq : Fact q.Prime,
      q % 8 = 7 ∧ (quadCharacter q).IsPrimitive ∧ (quadCharacter q).Odd ∧
      (∀ a : ℕ, 0 < a → a ≤ n → legendreSym q a = 1) ∧
      Real.log q ≤ 15 * ((n:ℝ)+1) ∧
      ∀ M : ℝ, (∀ i, ‖prefixSum (quadCharacter q) i‖ ≤ M) →
        (Real.log (Real.log q) - Real.log 15 - 1) * Real.sqrt q ≤ 2*Real.pi*M := by
  let : NeZero (forcingModulus n) := ⟨(forcing_positive n).ne'⟩
  have hm : 1000000 ≤ forcingModulus n :=
    Nat.mul_le_mul_left 8 (hn.trans le_primorial_self)
  obtain ⟨q,hq,e,hsize⟩ := explicit_linnik h hm
    (show IsUnit (-1 : ZMod (forcingModulus n)) from isUnit_neg_one)
  let H : Fact q.Prime := ⟨hq⟩
  have hlog : Real.log q ≤ 15 * ((n:ℝ)+1) := by
    linarith only [progression_size hq hm hsize, forcing_log n]
  refine ⟨q,forcing_large hq e,H,forcing_mod_eight e,forcing_primitive e,forcing_odd e,
    long_initial_segment e,hlog,?_⟩
  intro M hM
  have v := Real.log_le_log (Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq.one_lt)) hlog
  rw [Real.log_mul (by norm_num) (by positivity)] at v
  exact (mul_le_mul_of_nonneg_right (by linarith : Real.log (Real.log q) - Real.log 15 - 1 ≤
    Real.log ((n:ℝ)+1)-1) (Real.sqrt_nonneg _)).trans (forcing_paley e hM)

end EffectiveCharacterSumsAndLinnik
