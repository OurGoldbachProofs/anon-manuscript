import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant


variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

def cofactor (w : ZMod p → R) : Matrix (NZ p) (NZ p) R :=
  Matrix.of fun i j => w (j.val - i.val)

def punctured (w : ZMod p → R) : Matrix (Fin (p-1)) (Fin (p-1)) R :=
  (cofactor w).submatrix (arrange p) (arrange p)

variable [CharP R p]

theorem convolution (w : ZMod p → R) (i j : Fin (p-1)) :
    (punctured w * (Matrix.diagonal (node R p) * Matrix.vandermonde (node R p))) i j =
      ∑ a : ZMod p, w a * (node R p i + ι R p a) ^ (j.val+1) := by
  rw [Matrix.mul_apply]
  let x := (point i).val
  let f := fun y : ZMod p => w (y-x) * ι R p y ^ (j.val+1)
  trans ∑ k : Fin (p-1), f (point k).val
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply]
    change w ((point k).val - x) * (node R p k * node R p k ^ j.val) =
      w ((point k).val - x) * node R p k ^ (j.val+1)
    rw [pow_succ']
  rw [sum_punctured R f (by simp [f]), ← Equiv.sum_comp (Equiv.addLeft x) f]
  refine Finset.sum_congr rfl fun a _ => ?_
  change w ((x + a) - x) * ι R p (x + a) ^ (j.val + 1) = _
  rw [add_sub_cancel_left, map_add]
  rfl

theorem conjugacy (w : ZMod p → R) (hw : ∑ a, w a = 0) :
    punctured w * (Matrix.diagonal (node R p) * Matrix.vandermonde (node R p)) =
      Matrix.vandermonde (node R p) * powerTable w := by
  ext i j
  rw [convolution, power_action w hw]

theorem table_det (w : ZMod p → R) :
    (powerTable w).det = (∏ i, node R p i) *
      (∑ a : ZMod p, (a.val : R) * w a) ^ (p-1) := by
  rw [Matrix.det_of_isUpperTriangular (triangular w)]
  simp only [powerTable, Matrix.of_apply, le_refl, ↓reduceIte, coeff_leading, node_value,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Principal cofactor of the circulant difference kernel. The deleted zero
makes the positive powers a basis, and the constant term after convolution
is retained. No skew-symmetry hypothesis is needed. -/
theorem cofactor_det [IsDomain R] (w : ZMod p → R) (hw : ∑ a, w a = 0) :
    (cofactor w).det = (∑ a : ZMod p, (a.val : R) * w a) ^ (p-1) := by
  have h := congrArg Matrix.det (conjugacy w hw)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, table_det, Matrix.det_diagonal,
    punctured, Matrix.det_submatrix_equiv_self] at h
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr (node_inj (p := p) R)
  have hx : (∏ i, node R p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => node_ne R i
  apply mul_right_cancel₀ (mul_ne_zero hx hn)
  rw [h]
  ac_rfl

end Lec.Circulant

