import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideBase
import ListEdgeColoringPfaffianAndBurnsideSystems.LecApolar
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Wide

variable {m r p : ℕ}

def select (p : ℕ) (e : Y m r) (i : Fin m) : ZMod p := if e.1 = i then 1 else 0

theorem row_markers (m r p : ℕ) :
    (∏ e : Y m r, ∑ i, MvPolynomial.C (select p e i) * MvPolynomial.X i) =
      ∑ _ : Unit, MvPolynomial.C (1 : ZMod p) * ∏ i : Fin m, MvPolynomial.X i ^ r := by
  have h (e : Y m r) :
      (∑ i, MvPolynomial.C (select p e i) * MvPolynomial.X i) = MvPolynomial.X e.1 := by
    rw [Fintype.sum_eq_single e.1]
    · simp [select]
    intro i hi
    simp [select, Ne.symm hi]
  simp only [h, Fintype.prod_prod_type]
  simp

theorem column_markers (r p : ℕ) (a : Fin m) :
    (MvPolynomial.C (1 : ZMod p) + ∑ e : Y m r,
      MvPolynomial.C (select p e a) * MvPolynomial.X e) = B m r p a := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single a]
  · simp [B, select]
  intro i hi
  simp [select, hi]

theorem product_squarefree (m r p n : ℕ) :
    (∏ a, B m r p a ^ n).coeff (Sign.squarefree (Y m r)) =
      (n.descFactorial r : ZMod p) ^ m := by
  have h := Apolar.mixed n (fun _ : Fin m => (1 : ZMod p))
    (fun e : Y m r => select p e) (fun _ : Unit => (1 : ZMod p))
    (fun _ _ => r) (row_markers m r p)
  simp only [column_markers] at h
  simpa using h

theorem desc_residue (p r : ℕ) :
    ((p + r).descFactorial r : ZMod p) = (r.factorial : ZMod p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_mul, ih, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_add]

theorem product_residue (m r p : ℕ) :
    (∏ a, B m r p a ^ (p + r)).coeff (Sign.squarefree (Y m r)) =
      (r.factorial : ZMod p) ^ m := by
  rw [product_squarefree, desc_residue]

end Lec.Wide
