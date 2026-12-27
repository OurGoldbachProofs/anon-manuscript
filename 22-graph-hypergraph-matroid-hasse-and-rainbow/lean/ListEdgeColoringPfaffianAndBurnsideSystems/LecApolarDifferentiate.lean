import ListEdgeColoringPfaffianAndBurnsideSystems.LecApolarWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Apolar

variable {I E R : Type} [CommRing R] [DecidableEq I]

theorem pderiv_product (e : E) (t : Finset I) (Q : I → MvPolynomial E R) :
    MvPolynomial.pderiv e (∏ i ∈ t, Q i) =
      ∑ i ∈ t, MvPolynomial.pderiv e (Q i) * ∏ j ∈ t.erase i, Q j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, Finset.sum_insert hi,
      Finset.erase_insert hi, ih, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hn, Finset.prod_insert (fun hx =>
      hi (Finset.erase_subset j t hx)), mul_left_comm]

variable [Fintype E] [DecidableEq E]

noncomputable def affine (b : I → R) (L : E → I → R) (i : I) : MvPolynomial E R :=
  MvPolynomial.C (b i) + ∑ e, MvPolynomial.C (L e i) * MvPolynomial.X e

omit [DecidableEq I] in
theorem pderiv_affine (e : E) (b : I → R) (L : E → I → R) (i : I) :
    MvPolynomial.pderiv e (affine b L i) = MvPolynomial.C (L e i) := by
  simp [affine, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]

variable [Fintype I]

noncomputable def block (n : I → ℕ) (b : I → R) (L : E → I → R) : MvPolynomial E R :=
  ∏ i, affine b L i ^ n i

omit [DecidableEq E] in
theorem block_pred (i : I) (n : I → ℕ) (b : I → R) (L : E → I → R) :
    block (predAt n i) b L = affine b L i ^ (n i - 1) *
      ∏ j ∈ Finset.univ.erase i, affine b L j ^ n j := by
  rw [block, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [show predAt n i i = n i - 1 by simp [predAt]]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [predAt, (Finset.mem_erase.mp hj).1]

theorem pderiv_block (e : E) (n : I → ℕ) (b : I → R) (L : E → I → R) :
    MvPolynomial.pderiv e (block n b L) =
      ∑ i, MvPolynomial.C (L e i) * (MvPolynomial.C (n i : R) * block (predAt n i) b L) := by
  rw [block, pderiv_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_pow, pderiv_affine, block_pred, MvPolynomial.C_eq_natCast]
  ac_rfl

omit [DecidableEq I] [DecidableEq E] in
theorem constant_block (n : I → ℕ) (b : I → R) (L : E → I → R) :
    (block n b L).coeff 0 = ∏ i, b i ^ n i := by
  change MvPolynomial.constantCoeff (block n b L) = _
  simp [block, affine]

end Lec.Apolar
