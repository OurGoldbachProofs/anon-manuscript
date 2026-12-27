import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

/-- The three quadratic tests suffice in any characteristic. -/
theorem factor {R : Type*} [CommRing R] (x : R) :
    x ^ 8 - 16 = (x ^ 2 - 2) * (x ^ 2 + 2) * (x ^ 4 + 4) := by ring

theorem gaussian {R : Type*} [CommRing R] (i : R) (h : i ^ 2 = -1) :
    (1 + i) ^ 8 = 16 := by
  have h' : (1 + i) ^ 2 = 2 * i := by linear_combination h
  rw [show 8 = 2 * 4 by rfl, pow_mul, h', mul_pow, show 4 = 2 * 2 by rfl, pow_mul i, h]
  ring

theorem integral_gaussian : (1 + (⟨0, 1⟩ : GaussianInt)) ^ 8 = 16 := by
  apply gaussian
  decide +kernel

theorem finite_root (F : Type*) [Field F] [Fintype F] :
    ∃ x : F, x ^ 8 = 16 := by
  classical
  by_cases h : IsSquare (-1 : F)
  · obtain ⟨i, hi⟩ := h.exists_sq
    exact ⟨1 + i, gaussian i hi.symm⟩
  by_cases h' : IsSquare (2 : F)
  · obtain ⟨x, hx⟩ := h'.exists_sq
    exact ⟨x, by rw [show 8 = 2 * 4 by rfl, pow_mul, ← hx]; norm_num⟩
  have hm : IsSquare ((-1 : F) * 2) := by
    by_contra hn
    have hc := quadraticChar_neg_one_iff_not_isSquare.mpr hn
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr h,
      quadraticChar_neg_one_iff_not_isSquare.mpr h'] at hc
    norm_num at hc
  obtain ⟨x, hx⟩ := hm.exists_sq
  exact ⟨x, by rw [show 8 = 2 * 4 by rfl, pow_mul, ← hx]; norm_num⟩

theorem prime_root (p : ℕ) [Fact p.Prime] :
    ∃ x : ZMod p, x ^ 8 = 16 := finite_root (ZMod p)

theorem real_root : ∃ x : ℝ, x ^ 8 = 16 :=
  ⟨Real.sqrt 2, by rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num⟩

theorem dyadic_valuation : Padic.valuation (16 : ℚ_[2]) = 4 := by
  have h : Padic.valuation (2 : ℚ_[2]) = 1 := by
    simp
  rw [show (16 : ℚ_[2]) = 2 ^ 4 by norm_num, Padic.valuation_pow, h]
  norm_num

theorem dyadic_failure (x : ℚ_[2]) : x ^ 8 ≠ 16 := by
  intro h
  have e := congrArg Padic.valuation h
  rw [Padic.valuation_pow, dyadic_valuation] at e
  norm_num at e
  omega

theorem rational_failure (x : ℚ) : x ^ 8 ≠ 16 := by
  intro h
  apply dyadic_failure (x : ℚ_[2])
  exact_mod_cast h

theorem no_dyadic_sqrt (x : ℚ_[2]) : x ^ 2 ≠ 2 := by
  intro h
  apply dyadic_failure x
  rw [show 8 = 2 * 4 by rfl, pow_mul, h]
  norm_num

theorem root_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem norm_one_of_residue {p : ℕ} [Fact p.Prime] (x : ℤ_[p])
    (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (le_of_not_gt fun h => hx ((root_iff_norm_lt_one x).mpr h))

/-- A simple root at each odd prime gives a genuine local root. -/
theorem odd_local (p : ℕ) [hp : Fact p.Prime] (hne : p ≠ 2) :
    ∃ x : ℚ_[p], x ^ 8 = 16 := by
  obtain ⟨z, hz⟩ := prime_root p
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h := hp.out.two_le
    have : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  have hn : z ≠ 0 := by
    intro h
    have h16 : (2 : ZMod p) ^ 4 ≠ 0 := pow_ne_zero _ htwo
    apply h16
    rw [show (2 : ZMod p) ^ 4 = 16 by norm_num, ← hz, h]
    norm_num
  let a : ℤ_[p] := z.val
  have ha : PadicInt.toZMod a = z := by simp [a]
  let f : Polynomial ℤ := Polynomial.X ^ 8 - 16
  have hf : ∀ x : ℤ_[p], Polynomial.aeval x f = x ^ 8 - 16 := by
    intro x
    simp [f, map_ofNat]
  have hsmall : ‖Polynomial.aeval a f‖ < 1 := by
    rw [← root_iff_norm_lt_one, hf, map_sub, map_pow, ha, hz, map_ofNat, sub_self]
  have hunit : ‖Polynomial.aeval a f.derivative‖ = 1 := by
    apply norm_one_of_residue
    have h8 : (8 : ZMod p) ≠ 0 := by
      rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]
      exact pow_ne_zero _ htwo
    simp [f, map_ofNat, ha, h8, hn]
  obtain ⟨u, hu, _⟩ := hensels_lemma (a := a) (F := f) (by rwa [hunit, one_pow])
  rw [hf, sub_eq_zero] at hu
  exact ⟨u, by rw [← PadicInt.coe_pow, hu]; rfl⟩

/-- At 2 the strict Hensel bound is 1/8 < (1/2)^2. -/
theorem minus_seven : ∃ x : ℚ_[2], x ^ 2 = -7 := by
  let f : Polynomial ℤ := Polynomial.X ^ 2 + 7
  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  have hsmall : ‖Polynomial.aeval (1 : ℤ_[2]) f‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) f.derivative‖ ^ 2 := by
    norm_num [f, map_ofNat]
    rw [show (8 : ℤ_[2]) = 2 ^ 3 by norm_num, norm_pow, htwo]
    norm_num
  obtain ⟨x, hx, _⟩ := hensels_lemma hsmall
  simp [f, map_ofNat] at hx
  exact ⟨x, by rw [← PadicInt.coe_pow, eq_neg_of_add_eq_zero_left hx]; rfl⟩

open IntermediateField in
theorem dyadic_adjoin (E : Type*) [Field E] [Algebra ℚ_[2] E]
    (s : E) (hs : s ^ 2 = 7) :
    ∃ i : E, i ^ 2 = -1 ∧ ℚ_[2]⟮s⟯ = ℚ_[2]⟮i⟯ ∧ (1 + i) ^ 8 = 16 := by
  obtain ⟨u, hu⟩ := minus_seven
  let t := algebraMap ℚ_[2] E u
  have ht : t ^ 2 = -7 := by rw [show t = _ from rfl, ← map_pow, hu, map_neg, map_ofNat]
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[2] E).injective
  have ht' : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hi : (s / t) ^ 2 = -1 := by rw [div_pow, hs, ht]; norm_num
  refine ⟨s / t, hi, le_antisymm ?_ ?_, gaussian _ hi⟩
  · rw [adjoin_simple_le_iff]
    have hp := (ℚ_[2]⟮s / t⟯).mul_mem (mem_adjoin_simple_self _ _) ((ℚ_[2]⟮s / t⟯).algebraMap_mem u)
    change s / t * t ∈ ℚ_[2]⟮s / t⟯ at hp
    rwa [div_mul_cancel₀ s ht'] at hp
  · rw [adjoin_simple_le_iff]
    exact (ℚ_[2]⟮s⟯).div_mem (mem_adjoin_simple_self _ _) ((ℚ_[2]⟮s⟯).algebraMap_mem u)

/-- In the real quadratic algebra the square of a square has a unique
nonnegative rational square root whenever the given value is positive. -/
theorem half_power (x : QuadraticAlgebra ℚ 7 0) (t : ℚ) (ht : 0 < t)
    (h : (x ^ 2) ^ 2 = algebraMap ℚ _ (t ^ 2)) :
    x ^ 2 = algebraMap ℚ _ t := by
  let y := x ^ 2
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change (y ^ 2).re = _ at hr
  change (y ^ 2).im = _ at hi
  simp [sq] at hr hi
  have hy : y.re = x.re ^ 2 + 7 * x.im ^ 2 := by simp [y, sq, mul_assoc]
  have hp : 0 < y.re := by
    by_contra! hn
    have ha : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.im]
    have hb : x.im = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.im]
    have hz : x = 0 := by ext <;> simp [ha, hb]
    simp [y, hz, ht.ne'] at hr
  have hzi : y.im = 0 := by
    apply (mul_eq_zero.mp (show y.re * y.im = 0 by linarith)).resolve_left hp.ne'
  have hzr : y.re = t := by nlinarith
  change y = _
  ext <;> simp [hzi, hzr]

theorem quadratic_failure (x : QuadraticAlgebra ℚ 7 0) : x ^ 8 ≠ 16 := by
  intro h
  have h4 := half_power (x ^ 2) 4 (by norm_num) (by norm_num [← pow_mul, h, map_ofNat])
  have h2 := half_power x 2 (by norm_num) (by norm_num at h4 ⊢; exact h4)
  have hr := congrArg QuadraticAlgebra.re h2
  have hi := congrArg QuadraticAlgebra.im h2
  simp [sq] at hr hi
  rcases mul_eq_zero.mp (show x.re * x.im = 0 by linarith) with hx | hx
  · have sf : Squarefree (7 : ℤ) := (show Prime (7 : ℤ) by norm_num).squarefree
    have ne := Rat.sq_mul_squarefree_unique
      (show Squarefree (2 : ℤ) from (show Prime (2 : ℤ) by norm_num).squarefree)
      sf 1 x.im one_ne_zero (by norm_num; nlinarith)
    norm_num at ne
  · apply rational_failure x.re
    rw [show 8 = 2 * 4 by rfl, pow_mul, show x.re ^ 2 = 2 by nlinarith]
    norm_num

end GaloisEmbeddingAndMassey.Wang

