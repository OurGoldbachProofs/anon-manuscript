import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynn
import Mathlib.Data.Nat.Choose.Multinomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

/-- All nonnegative rows of the given line sum. -/
abbrev Line (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) :=
  ↥((Finset.univ : Finset I).piAntidiag (q - 1))

variable {q : ℕ}

theorem line_sum (r : Line I q) : ∑ j, r.val j = q - 1 :=
  (Finset.mem_piAntidiag.mp r.property).1

noncomputable def lineWeight (M : Matrix I I R) (i : I) (r : Line I q) : R :=
  (Nat.multinomial Finset.univ r.val : R) * ∏ j, M i j ^ r.val j

noncomputable def lineTerm (M : Matrix I I R) (i : I) (r : Line I q) :
    MvPolynomial I R :=
  MvPolynomial.C (lineWeight M i r) * ∏ j, MvPolynomial.X j ^ r.val j

theorem line_expand (M : Matrix I I R) (i : I) (q : ℕ) :
    linear M i ^ (q - 1) = ∑ r : Line I q, lineTerm M i r := by
  rw [linear, Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [lineTerm, lineWeight, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    MvPolynomial.C_eq_natCast, mul_assoc]

theorem matrix_expansion (M : Matrix I I R) (q : ℕ) :
    rows q M = ∑ L : I → Line I q, ∏ i, lineTerm M i (L i) := by
  simp only [rows, line_expand]
  exact Fintype.prod_sum (κ := fun _ : I => Line I q) (lineTerm M)

noncomputable def column (L : I → Line I q) (j : I) : ℕ := ∑ i, (L i).val j

theorem product_lineTerm (M : Matrix I I R) (L : I → Line I q) :
    (∏ i, lineTerm M i (L i)) =
      MvPolynomial.C (∏ i, lineWeight M i (L i)) *
      ∏ j, MvPolynomial.X j ^ column L j := by
  simp only [lineTerm, Finset.prod_mul_distrib, map_prod, column]
  congr 1
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem column_target (L : I → Line I q) :
    target I q = Finsupp.indicator Finset.univ (fun j _ => column L j) ↔
      ∀ j, column L j = q - 1 := by
  rw [Finsupp.ext_iff]
  simp [Finsupp.indicator_apply, eq_comm]

theorem extract_expansion (M : Matrix I I R) (q : ℕ) :
    extract q M = ∑ L : I → Line I q, if ∀ j, column L j = q - 1 then
      ∏ i, lineWeight M i (L i) else 0 := by
  rw [extract, matrix_expansion, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [product_lineTerm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  simp only [column_target, mul_ite, mul_one, mul_zero]

end Lec.Glynn
