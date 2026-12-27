import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewWeighted
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {V E : Type} {m d : ℕ} [Fintype E] (J : Slots m ≃ V)
  (R : Type) [CommRing R] (I : Sign.Flags E V d)

/-- Every edge contributes +X from the false to the true endpoint and -X
in reverse. Contributions add for parallel edges and cancel on loops. -/
def graphMatrix : Matrix (Slots m) (Slots m) (MvPolynomial E R) :=
  incidence (target J I) (fun e => MvPolynomial.X e)

theorem graph_alt : Alternating (graphMatrix J R I) :=
  incidence_alt J I _

variable [DecidableEq E] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem indicator_monomial (s : Finset E) (u : ℤˣ) :
    MvPolynomial.monomial (Sign.indicator s) (Sign.signIn R u) =
      Sign.signIn (MvPolynomial E R) u * ∏ e ∈ s, MvPolynomial.X e := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  have he : MvPolynomial.C (Sign.signIn R u) = Sign.signIn (MvPolynomial E R) u := by
    simp [Sign.signIn]
  rw [he]
  congr 1
  simp [Sign.indicator_apply, apply_ite]

theorem raw_graph :
    raw (graphMatrix J R I) =
      (2 ^ m * (m.factorial : MvPolynomial E R)) * Sign.pfaffian J R I := by
  rw [graphMatrix, raw_weighted, Sign.pfaffian, Sign.matchingPolynomial]
  simp only [indicator_monomial]

theorem graph_det_int :
    (graphMatrix J ℤ I).det = Sign.pfaffian J ℤ I ^ 2 := by
  have h := raw_sq (graph_alt J ℤ I)
  rw [raw_graph, mul_pow] at h
  have h₂ : (2 : MvPolynomial E ℤ) ≠ 0 := by
    intro h'
    have he := congrArg MvPolynomial.constantCoeff h'
    rw [show (2 : MvPolynomial E ℤ) = 1 + 1 by exact one_add_one_eq_two.symm,
      map_add, map_one, map_zero] at he
    norm_num at he
  have hf : (m.factorial : MvPolynomial E ℤ) ≠ 0 := by
    intro h'
    have he := congrArg MvPolynomial.constantCoeff h'
    rw [map_natCast, map_zero] at he
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) he
  exact (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ h₂) hf)) h).symm

end Lec.Skew

