import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynnTruncate
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I : Type} [Fintype I] [DecidableEq I]
    {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The target coefficient transforms by the determinant character to power
p minus one. Elementary row additions contribute nothing after truncation. -/
theorem transform (B M : Matrix I I K) :
    extract p (B * M) = B.det ^ (p - 1) * extract p M := by
  refine Matrix.diagonal_transvection_induction
    (fun A => ∀ N : Matrix I I K, extract p (A * N) = A.det ^ (p - 1) * extract p N) B
    (fun a _ N => extract_diag p N a) ?_ ?_ M
  · rintro ⟨i, j, hij, c⟩ N
    change extract p (Matrix.transvection i j c * N) =
      (Matrix.transvection i j c).det ^ (p - 1) * extract p N
    rw [Matrix.det_transvection_of_ne i j hij, one_pow, one_mul, extract_transvection _ _ _ hij]
  intro A C ha hc N
  rw [Matrix.mul_assoc, ha, hc, Matrix.det_mul, mul_pow, mul_assoc]

theorem field_formula (M : Matrix I I K) : extract p M = M.det ^ (p - 1) := by
  simpa only [Matrix.mul_one, extract_one, mul_one] using transform p M 1

variable {R S : Type} [CommRing R] [CommRing S]

theorem extract_map (p : ℕ) (φ : R →+* S) (M : Matrix I I R) :
    φ (extract p M) = extract p (φ.mapMatrix M) := by
  unfold extract
  rw [← MvPolynomial.coeff_map]
  simp [rows, linear, RingHom.mapMatrix_apply]

/-- Glynn's determinant coefficient identity in row-marker form. In particular
the base ring can itself be a polynomial ring over the prime field. -/
theorem formula [IsDomain R] [CharP R p] (M : Matrix I I R) :
    extract p M = M.det ^ (p - 1) := by
  apply IsFractionRing.injective R (FractionRing R)
  rw [extract_map, field_formula, map_pow, RingHom.map_det]

theorem macmahon [IsDomain R] [CharP R p] (M : Matrix I I R) :
    M.det ^ (p - 1) = (∏ i, (∑ j, MvPolynomial.C (M i j) *
      MvPolynomial.X j) ^ (p - 1)).coeff (target I p) :=
  (formula p M).symm

end Lec.Glynn
