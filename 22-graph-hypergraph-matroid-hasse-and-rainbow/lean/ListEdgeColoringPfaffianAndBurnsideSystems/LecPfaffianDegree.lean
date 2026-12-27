import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPfaffian
import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

variable {E B V R : Type} [Fintype E] [DecidableEq E] [Fintype B]
    [Fintype V] [DecidableEq V] [CommRing R] {d : ℕ}

theorem indicator_degree (s : Finset E) :
    (Sign.indicator s).degree = s.card := by
  rw [Finsupp.degree_eq_sum]
  simp [Sign.indicator_apply]

omit [DecidableEq E] [DecidableEq V] in
theorem flags_card (J : (B × Bool) ≃ V) (I : Sign.Flags E V d) :
    d * Fintype.card B = Fintype.card E := by
  have h := Fintype.card_congr I
  rw [Fintype.card_prod, Fintype.card_prod, ← Fintype.card_congr J, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, mul_comm _ d, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h.symm

omit [Fintype V] [DecidableEq V] in
theorem matching_degree (J : (B × Bool) ≃ V) {I : Sign.Flags E V d}
    (w : Sign.Matching I → R) :
    (Sign.matchingPolynomial w).totalDegree ≤ Fintype.card B := by
  unfold Sign.matchingPolynomial
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ => ?_
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  change (Sign.indicator m.val).degree ≤ _
  rw [indicator_degree, Sign.perfect_card J m.property, Fintype.card_coe]

theorem pfaffian_degree (J : (B × Bool) ≃ V) (R : Type) [CommRing R]
    (I : Sign.Flags E V d) :
    (Sign.pfaffian J R I ^ d).totalDegree ≤ Fintype.card E := by
  apply (MvPolynomial.totalDegree_pow _ _).trans
  rw [← flags_card J I, Sign.pfaffian]
  exact Nat.mul_le_mul_left d (matching_degree J _)

end Lec
