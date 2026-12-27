import ListEdgeColoringPfaffianAndBurnsideSystems.LecConvolutionTwo
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Convolution

variable {K R B : Type} [Field K] [Fintype K] [DecidableEq K]
    [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP R p]

omit [Fintype K] [DecidableEq K] in
theorem additive_exponent (p : ℕ) [CharP K p] (x : K) : p • x = 0 := by
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Over the additive group of a field of order p^k, the kernel has dimension
at least p^(k-1) for any weight of augmentation zero. -/
theorem field_nullity {k : ℕ} (hK : Fintype.card K = p ^ (k + 1)) (w : K → R)
    (hw : ∑ x, w x = 0) : p ^ k ≤ Fintype.card K - (matrix w).rank := by
  have h := convolution_defect w (additive_exponent p) hw
  rw [hK, pow_succ'] at h
  rw [hK, pow_succ']
  exact Nat.le_of_mul_le_mul_left h (Fact.out : p.Prime).pos

variable [Fintype B] [DecidableEq B]

/-- The formal cofactor polynomial vanishes identically. No specialization of
the indeterminates is needed. -/
theorem polynomial_cofactor {W : Type} (hp : Odd p)
    (w : K → MvPolynomial W R) (hw : ∀ x, w (-x) = -w x)
    (hq : p < Fintype.card K) (hb : Fintype.card B + 1 = Fintype.card K)
    (r c : B → K) : ((matrix w).submatrix r c).det = 0 :=
  skew_cofactor hp w (additive_exponent p) hw hq hb r c

theorem galois_cofactor {W : Type} {k : ℕ} (hp : Odd p) (hk : 1 < k)
    (w : GaloisField p k → MvPolynomial W (ZMod p)) (hw : ∀ x, w (-x) = -w x)
    (hb : Fintype.card B + 1 = p ^ k) (r c : B → GaloisField p k) :
    ((matrix w).submatrix r c).det = 0 := by
  classical
  let := Fintype.ofFinite (GaloisField p k)
  have hq : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega)]
  have hlt : p < p ^ k := by
    simpa using Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hk
  exact polynomial_cofactor hp w hw (hq ▸ hlt) (hb.trans hq.symm) r c

end Lec.Convolution
