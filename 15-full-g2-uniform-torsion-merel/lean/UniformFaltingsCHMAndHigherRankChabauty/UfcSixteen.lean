import UniformFaltingsCHMAndHigherRankChabauty.UfcSquareClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

theorem obstructionFive (x : ℚ) : x^3 + 64 ≠ 12*x^2 := by
  intro h
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [← x.num_div_den] at h
  field_simp at h
  have hi : x.num^3 + 64*(x.den : ℤ)^3 = 12*x.num^2*x.den := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 5) hi
  push_cast at hz
  have small : ∀ p q : ZMod 5, p^3 + 64*q^3 = 12*p^2*q → p = 0 ∧ q = 0 := by decide
  obtain ⟨hp,hq'⟩ := small _ _ hz
  have hc := (reduced x).map (Int.castRingHom (ZMod 5))
  simp [hp,hq',isCoprime_zero_left] at hc
  revert hc
  decide

theorem mordellSixteen (x y : ℚ) : y^2 = x^3 + 16 ↔ x = 0 ∧ (y = 4 ∨ y = -4) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h,hx]; norm_num)⟩
    let a := 36*x^3 + y*(x^3-128)
    let b := 36*x^3 - y*(x^3-128)
    let c := 6*x*(x^3+64)
    have hc : c ≠ 0 := mul_ne_zero (by positivity) (by nlinarith [sq_nonneg y])
    have hab : a^3 + b^3 = c^3 := by
      unfold a b c
      linear_combination 216*x^3*(x^3-128)^2 * h
    have h0 : a = 0 ∨ b = 0 := by
      by_contra! hn
      exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b c hn.1 hn.2 hc hab
    have h1 : (a+b)^3 = c^3 := by
      rw [← hab]
      rcases h0 with ha|hb
      · simp [ha]
      · simp [hb]
    have h2 := (show Odd 3 by decide).pow_injective h1
    apply (obstructionFive x ?_).elim
    apply mul_left_cancel₀ hx
    unfold a b c at h2
    linarith
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num

end Ufc
