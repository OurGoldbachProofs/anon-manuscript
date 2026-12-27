import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Wide

variable {E : Type} [Fintype E] {m r p : ℕ}

/-- Squarefree extraction may be performed in either order on disjoint sets
of variables. -/
theorem squarefree_split {S T : Type} [Fintype T] [CommRing S]
    (P : MvPolynomial (E ⊕ T) S) :
    P.coeff (Sign.squarefree (E ⊕ T)) =
    (((MvPolynomial.sumAlgEquiv S E T) P).coeff (Sign.squarefree E)).coeff
      (Sign.squarefree T) := by
  have he : Sign.squarefree (E ⊕ T) =
      (Sign.squarefree E).sumElim (Sign.squarefree T) := by
    ext x
    cases x <;> simp
  rw [he]
  simp [MvPolynomial.sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem lift_value (P : MvPolynomial (E ⊕ Y m r) (ZMod p)) (c : ZMod p)
    (h : ((MvPolynomial.sumAlgEquiv (ZMod p) E (Y m r)) P).coeff (Sign.squarefree E) =
      MvPolynomial.C c * ∏ a, B m r p a ^ (p + r)) :
    P.coeff (Sign.squarefree (E ⊕ Y m r)) = c * (r.factorial : ZMod p) ^ m := by
  rw [squarefree_split, h, MvPolynomial.coeff_C_mul, product_residue]

variable [Fact p.Prime]

theorem lift (hr : r < p) (P : MvPolynomial (E ⊕ Y m r) (ZMod p)) (c : ZMod p)
    (hc : c ≠ 0)
    (h : ((MvPolynomial.sumAlgEquiv (ZMod p) E (Y m r)) P).coeff (Sign.squarefree E) =
      MvPolynomial.C c * ∏ a, B m r p a ^ (p + r)) :
    P.coeff (Sign.squarefree (E ⊕ Y m r)) ≠ 0 := by
  rw [lift_value P c h]
  refine mul_ne_zero hc (pow_ne_zero _ ?_)
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  exact hr.not_ge

/-- Once the number of auxiliary variables per block reaches the characteristic,
this exact coefficient vanishes for every nonempty set of blocks. -/
theorem lift_vanish (hm : m ≠ 0) (hr : p ≤ r)
    (P : MvPolynomial (E ⊕ Y m r) (ZMod p)) (c : ZMod p)
    (h : ((MvPolynomial.sumAlgEquiv (ZMod p) E (Y m r)) P).coeff (Sign.squarefree E) =
      MvPolynomial.C c * ∏ a, B m r p a ^ (p + r)) :
    P.coeff (Sign.squarefree (E ⊕ Y m r)) = 0 := by
  have hz : (r.factorial : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    exact hr
  rw [lift_value P c h, hz, zero_pow hm, mul_zero]

end Lec.Wide
