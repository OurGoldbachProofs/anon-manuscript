import ListEdgeColoringPfaffianAndBurnsideSystems.LecConvolutionRank
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Convolution

variable {A R : Type} [Fintype A] [AddCommGroup A] [CommRing R] [IsDomain R]
    {p : ℕ} [Fact p.Prime] [CharP R p]

theorem skew_sum (hp : Odd p) (w : A → R) (hw : ∀ x, w (-x) = -w x) :
    ∑ x, w x = 0 := by
  have h : (∑ x, w x) = -∑ x, w x := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.neg A) w (fun x => -w x)
      (fun x => by change w x = -w (-x); rw [hw, neg_neg])
  have htwo : (2 : R) ≠ 0 := by
    have hlt : 2 < p := by
      have hge := (Fact.out : p.Prime).two_le
      rw [Nat.odd_iff] at hp
      omega
    simpa using mt (CharP.cast_eq_zero_iff R p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  apply (mul_eq_zero.mp _).resolve_left htwo
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  exact h

variable [DecidableEq A]

theorem convolution_defect (w : A → R) (ha : ∀ x : A, p • x = 0)
    (hw : ∑ x, w x = 0) : Fintype.card A ≤ p * (Fintype.card A - (matrix w).rank) :=
  rank_defect _ (nilpotent w ha hw)

theorem skew_defect (hp : Odd p) (w : A → R) (ha : ∀ x : A, p • x = 0)
    (hw : ∀ x, w (-x) = -w x) :
    Fintype.card A ≤ p * (Fintype.card A - (matrix w).rank) :=
  convolution_defect w ha (skew_sum hp w hw)

variable {B : Type} [Fintype B] [DecidableEq B]

theorem convolution_cofactor (w : A → R) (ha : ∀ x : A, p • x = 0)
    (hw : ∑ x, w x = 0) (hq : p < Fintype.card A)
    (hb : Fintype.card B + 1 = Fintype.card A) (r c : B → A) :
    ((matrix w).submatrix r c).det = 0 :=
  cofactor_zero (matrix w) (nilpotent w ha hw) hq hb r c

theorem skew_cofactor (hp : Odd p) (w : A → R) (ha : ∀ x : A, p • x = 0)
    (hw : ∀ x, w (-x) = -w x) (hq : p < Fintype.card A)
    (hb : Fintype.card B + 1 = Fintype.card A) (r c : B → A) :
    ((matrix w).submatrix r c).det = 0 :=
  convolution_cofactor w ha (skew_sum hp w hw) hq hb r c

end Lec.Convolution
