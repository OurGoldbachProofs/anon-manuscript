module

public import GRHPillars.TwistPerron

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset ArithmeticFunction Filter
open scoped Classical

/-- Absolute convergence at s = 1 fails for every modulus and tail. Removing
the prime divisors of q from the set of all primes only removes finitely many. -/
theorem moebius_char_not_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    ¬ Summable (fun n : ℕ =>
      χ (↑(Y+1+n : ℕ)) * (moebius (Y+1+n) : ℂ) / ((Y+1+n : ℕ) : ℂ)) := by
  intro ht
  let f : ℕ → ℂ := fun n => χ n * (moebius n : ℂ) / n
  have h : Summable f := (summable_nat_add_iff (Y+1)).mp
    (ht.congr fun n => congrArg f (Nat.add_comm _ _))
  apply Nat.Primes.not_summable_one_div
  apply (h.norm.comp_injective Nat.Primes.coe_nat_injective).congr_cofinite
  have hs := q.primeFactors.finite_toSet.preimage Nat.Primes.coe_nat_injective.injOn
  filter_upwards [hs.eventually_cofinite_notMem] with p hp
  have hc : p.val.Coprime q := p.property.coprime_iff_not_dvd.mpr fun hd =>
    hp (Nat.mem_primeFactors.mpr ⟨p.property, hd, NeZero.ne q⟩)
  have hu := (ZMod.isUnit_iff_coprime p.val q).mpr hc
  have hn : ‖χ (p.val : ZMod q)‖ = 1 := χ.unit_norm_eq_one hu.unit
  simp [Function.comp, f, hn, moebius_apply_prime p.property]

namespace Twist

/-- A character estimate with any common bound B transfers to a reduced
residue class without loss. The orthogonality factor cancels the number of
characters, even when q = 1. -/
theorem projection {q a X : ℕ} [NeZero q] (ha : a.Coprime q) {B : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Icc 1 X, coeff χ n‖ ≤ B) :
    |∑ n ∈ Icc 1 X with n % q = a % q, (moebius n : ℝ)| ≤ B := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have he (n : ℕ) :
      (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * coeff χ n) =
        (q.totient : ℂ) * (if n % q = a % q then (moebius n : ℂ) else 0) := by
    simp only [coeff, ← mul_assoc, ← sum_mul]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    simp [ZMod.natCast_eq_natCast_iff', mul_ite, ite_mul, eq_comm (a := a % q)]
  have hp : (∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q)⁻¹ * ∑ n ∈ Icc 1 X, coeff χ n) =
      (q.totient : ℂ) * ((∑ n ∈ Icc 1 X with n % q = a % q, (moebius n : ℝ) : ℝ) : ℂ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [he]
    rw [← mul_sum]
    simp [sum_filter, apply_ite Complex.ofReal]
  have H := (norm_sum_le univ (fun χ : DirichletCharacter ℂ q =>
    χ (a : ZMod q)⁻¹ * ∑ n ∈ Icc 1 X, coeff χ n)).trans (sum_le_card_nsmul _ _ B
    (fun χ _ => (norm_mul_le (χ (a : ZMod q)⁻¹) (∑ n ∈ Icc 1 X, coeff χ n)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ))))
  rw [hp, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, card_univ,
    Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    nsmul_eq_mul] at H
  exact le_of_mul_le_mul_left H (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

end Twist
end
end GRHPillars
