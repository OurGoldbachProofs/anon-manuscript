import ListEdgeColoringPfaffianAndBurnsideSystems.LecApolarDifferentiate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Apolar

variable {I E A R : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] [CommRing R]

omit [DecidableEq I] in
theorem indicator_insert {e : E} {s : Finset E} (he : e ∉ s) :
    Sign.indicator (insert e s) = Sign.indicator s + Finsupp.single e 1 := by
  ext i
  by_cases hi : i = e
  · subst i
    simp [he]
  simp [hi]

omit [DecidableEq I] in
theorem remove_variable {e : E} {s : Finset E} (he : e ∉ s) (P : MvPolynomial E R) :
    P.coeff (Sign.indicator (insert e s)) =
      (MvPolynomial.pderiv e P).coeff (Sign.indicator s) := by
  rw [indicator_insert he, MvPolynomial.coeff_pderiv]
  simp [he]

/-- Match each successive extraction of a squarefree variable with multiplication
by the corresponding linear form in the row markers. This identity requires
neither invertible factorials nor restrictions on the characteristic. -/
theorem duality (s : Finset E) (n : I → ℕ) (b : I → R) (L : E → I → R) :
    (block n b L).coeff (Sign.indicator s) =
      pair n b (∏ e ∈ s, ∑ i, MvPolynomial.C (L e i) * MvPolynomial.X i) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have h : Sign.indicator (∅ : Finset E) = 0 := by ext; simp
    rw [h, constant_block, Finset.prod_empty, pair_one]
  | @insert e s he ih =>
    rw [remove_variable he, pderiv_block, MvPolynomial.coeff_sum, Finset.prod_insert he,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, ih, mul_assoc, pair_C, pair_X]

omit [DecidableEq I] in
theorem indicator_univ : Sign.indicator (Finset.univ : Finset E) = Sign.squarefree E := by
  ext
  simp

/-- Mixed coefficient formula, including repeated exponents and arbitrary offsets. -/
theorem mixed [Fintype A] (N : ℕ) (b : I → R) (L : E → I → R)
    (s : A → R) (j : A → I → ℕ)
    (h : (∏ e, ∑ i, MvPolynomial.C (L e i) * MvPolynomial.X i) =
      ∑ σ, MvPolynomial.C (s σ) * ∏ i, MvPolynomial.X i ^ j σ i) :
    (∏ i, (MvPolynomial.C (b i) + ∑ e, MvPolynomial.C (L e i) *
      MvPolynomial.X e) ^ N).coeff (Sign.squarefree E) =
      ∑ σ, s σ * ∏ i, ((N.descFactorial (j σ i) : R) * b i ^ (N - j σ i)) := by
  change (block (fun _ => N) b L).coeff _ = _
  rw [← indicator_univ, duality, h, map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [pair_C, pair_product]

end Lec.Apolar
