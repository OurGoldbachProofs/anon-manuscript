module

public import GRHApex.ClassNumber
public import GRHApex.DiscriminantCharacter
public import GRHApex.IdealConvolution
public import GRHApex.PrimeIdeals
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open NumberField GRHPillars GRHDeep Real

variable (K : Type*) [Field K] [NumberField K]

/-- Number of ideals of rational prime norm, including the prime 2.
The formula holds in real and imaginary quadratic fields. -/
theorem prime_ideal_count (h : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} : ℂ) =
      1 + (primeSymbol (discr K) p : ℂ) := by
  obtain ⟨B,hB⟩ := IQ.basis_exists K h
  have : Fact p.Prime := ⟨hp⟩
  change ((IQ.ideals K p).ncard : ℂ) = _
  rw [IQ.prime_norm_card K hp,IQ.hom_card K B hB,IQ.discriminant K B hB,IQ.roots_count]

theorem quadratic_zeta_eq (h : Module.finrank ℚ K = 2) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : ∀ p : ℕ, p.Prime → χ p = (primeSymbol (discr K) p : ℂ))
    (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * χ.LFunction s := by
  refine IQ.factorization K χ h ?_ ?_ s hs
  · intro p hp
    rw [hχ p hp,primeSymbol]
    split
    · rcases ZMod.isQuadratic_χ₈ (discr K) with he|he|he <;> simp [he]
    · rcases jacobiSym.trichotomy (discr K) p with he|he|he <;> simp [he]
  · intro p hp
    rw [hχ p hp]
    exact prime_ideal_count K h p hp

namespace IQ

theorem negative_discr [IsTotallyComplex K] (h : Module.finrank ℚ K = 2) :
    discr K = -((discr K).natAbs : ℤ) := by
  have he := sign_discr K
  rw [one_complex K h,pow_one] at he
  have hn : discr K < 0 := Int.sign_eq_neg_one_iff_neg.mp he
  omega

theorem discr_size (h : Module.finrank ℚ K = 2) {d : ℕ} (hd : discr K = -(d:ℤ)) :
    2 ≤ d ∧ (d % 4 = 0 ∨ d % 4 = 3) := by
  obtain ⟨B,hB⟩ := basis_exists K h
  have hs := abs_discr_gt_two (K := K) (by omega)
  have ht := QuadraticAlgebra.discr_emod_four_eq_zero_or_one (constantTerm K B) (linearTerm K B)
  rw [QuadraticAlgebra.discr_def,pow_two,← discriminant K B hB] at ht
  rw [hd, abs_neg, abs_of_nonneg (Int.natCast_nonneg d)] at hs
  rw [hd] at ht
  omega

end IQ

/-- The character has modulus equal to the absolute field discriminant.
No splitting, integral basis or analytic factorization is assumed. -/
theorem imaginary_quadratic_zeta (h : Module.finrank ℚ K = 2)
    {d : ℕ} [NeZero d] (hd : discr K = -(d:ℤ)) :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ)) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) ∧
      χ.LFunction 1 = (dedekindZeta_residue K : ℂ) := by
  obtain ⟨h2,hm⟩ := IQ.discr_size K h hd
  obtain ⟨χ,hχ,he⟩ := IQ.character_exists h2 hm
  have hf := quadratic_zeta_eq K h χ (by rw [hd]; exact he)
  exact ⟨χ,hχ,he,hf,residue_L_one K χ hχ hf⟩

/-- Littlewood bounds for the actual ideal class number. -/
theorem class_number_bounds (hg : PrimitiveGRH) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (h : Module.finrank ℚ K = 2) {d : ℕ} (hd : discr K = -(d:ℤ)) :
    √(d:ℝ) / (400 * π * log (log (3 * (d:ℝ)))) ≤ (classNumber K : ℝ) ∧
    (classNumber K : ℝ) ≤ (1600 / π) * √(d:ℝ) * log (log (3 * (d:ℝ))) := by
  have h2 := (IQ.discr_size K h hd).1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨χ,hχ,_,hf,_⟩ := imaginary_quadratic_zeta K h hd
  exact IQ.bounds K hg h hd h2 χ hχ hf

/-- Intrinsic version for every imaginary quadratic number field. -/
theorem imaginary_quadratic_class_number (hg : PrimitiveGRH) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (h : Module.finrank ℚ K = 2) :
    let d := ((discr K).natAbs : ℝ)
    √d / (400 * π * log (log (3 * d))) ≤ (classNumber K : ℝ) ∧
      (classNumber K : ℝ) ≤ (1600 / π) * √d * log (log (3 * d)) :=
  class_number_bounds hg K h (IQ.negative_discr K h)

end
end GRHApex
