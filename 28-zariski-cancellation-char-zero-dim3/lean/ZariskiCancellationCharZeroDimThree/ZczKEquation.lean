import ZariskiCancellationCharZeroDimThree.ZczCylinder
import ZariskiCancellationCharZeroDimThree.ZczLLeibniz
import ZariskiCancellationCharZeroDimThree.ZczLInvariants
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [CommRing k]

def eqn : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 3 ^ 3 + MvPolynomial.X 0

abbrev Three := Charts.Hyp (eqn k)
abbrev A := Polynomial (Three k)
def x : A k := Charts.base (eqn k) 0
def y : A k := Charts.base (eqn k) 2
def z : A k := -Charts.base (eqn k) 1
def t : A k := Charts.base (eqn k) 3
def w : A k := Polynomial.X

theorem eval_zero {R : Type} [CommRing R] [Algebra k R] (v : Fin 4 → R) :
    MvPolynomial.aeval v (eqn k) = 0 ↔ v 0^2 * v 1 + v 2^2 + v 3^3 + v 0 = 0 := by
  simp [eqn]

theorem relation : x k^2 * z k = y k^2 + x k + t k^3 := by
  have h := (eval_zero k (R := A k) (Charts.base (eqn k))).mp (Charts.base_zero (eqn k))
  change x k^2 * Charts.base (eqn k) 1 + y k^2 + t k^3 + x k = 0 at h
  rw [z, mul_neg]
  apply neg_eq_iff_add_eq_zero.mpr
  rw [add_right_comm, add_assoc, add_assoc] at h
  rwa [add_assoc (y k^2)]

variable {k}

abbrev Vec (K B : Type) [CommRing K] [CommRing B] [Algebra K B] := Derivation K B B
def Dies {R : Type} [CommRing R] [Algebra k R] (D : Vec k R) (a : R) := ∃ n : ℕ, (D^[n]) a = 0

end

end ZariskiCancellationCharZeroDimThree.Cubic
