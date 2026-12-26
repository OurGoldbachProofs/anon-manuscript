module

public import GRHApex.FundamentalField
public import GRHApex.QuadraticUnits
public import GRHApex.QuadraticNonresidue

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars GRHDeep NumberField Real

/-- Specialize the least-prime statement to Mathlib's predicate. -/
theorem least_fundamental_nonresidue (hg : PrimitiveGRH) (D : ℤ)
    (hd : D.IsFundamentalDiscr) (hs : ¬ IsSquare D) :
    ∃ r : ℕ, IsLeast {p : ℕ | p.Prime ∧ primeSymbol D p = -1} r ∧
      (r:ℝ) ≤ 2 * 10^37 * log (3 * (D.natAbs:ℝ))^2 := by
  apply least_discriminant_nonresidue hg D hs
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hd with ⟨_,h⟩ | ⟨he,h,_⟩
  · exact Or.inl (Int.squarefree_natAbs.mpr h)
  · exact Or.inr ⟨D / 4,by omega,Int.squarefree_natAbs.mpr h⟩

/-- The zeta factorization and the value at one for the explicit field
ℚ(√−d), including the full correction for the prime two. -/
theorem fundamental_zeta (d : ℕ) [NeZero d] (hd : Int.IsFundamentalDiscr (-(d:ℤ))) :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ)) ∧
      (∀ s : ℂ, 1 < s.re →
        dedekindZeta (ImaginaryField d) s = riemannZeta s * χ.LFunction s) ∧
      χ.LFunction 1 = (dedekindZeta_residue (ImaginaryField d) : ℂ) :=
  imaginary_quadratic_zeta _ (imaginary_degree d) (imaginary_discriminant d hd)

/-- Explicit two-sided bounds for every negative fundamental discriminant. -/
theorem fundamental_class_number (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (-(d:ℤ))) :
    √(d:ℝ) / (400 * π * log (log (3 * (d:ℝ)))) ≤ (classNumber (ImaginaryField d) : ℝ) ∧
    (classNumber (ImaginaryField d) : ℝ) ≤ (400 / π) * √(d:ℝ) * log (log (3 * (d:ℝ))) := by
  have := imaginary_totally_complex d hd
  exact class_number_two_sided _ hg (imaginary_degree d) (imaginary_discriminant d hd)

/-- In particular, take any prime congruent to three modulo four. -/
theorem prime_class_number (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    √(p:ℝ) / (400 * π * log (log (3 * (p:ℝ)))) ≤ (classNumber (ImaginaryField p) : ℝ) ∧
    (classNumber (ImaginaryField p) : ℝ) ≤ (400 / π) * √(p:ℝ) * log (log (3 * (p:ℝ))) := by
  apply fundamental_class_number hg p
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by omega,?_⟩)
  rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
  exact (@Fact.out p.Prime _).squarefree

end
end GRHApex
