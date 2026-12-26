import AlgebraicLifting.Macaulay.Degree
import AlgebraicLifting.Macaulay.BinarySylvester
import AlgebraicLifting.Macaulay.Ternary
import AlgebraicLifting.Macaulay.Universal

/-! Exact degree of each coefficient block and compatibility in low dimensions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

theorem universal_multidegree (hd : ∀ i, 0 < d i) (i : Fin n) :
    (universalRes d hd).weightedTotalDegree (familyWeight d i) = ∏ j ∈ univ.erase i, d j :=
  quotient_multidegree hd (determinant_formula hd) i

theorem universal_homogeneous (hd : ∀ i, 0 < d i) (i : Fin n) :
    (universalRes d hd).IsWeightedHomogeneous (familyWeight d i) (∏ j ∈ univ.erase i, d j) :=
  quotient_homogeneous hd (determinant_formula hd) i

theorem macaulay_scale (hd : ∀ i, 0 < d i) (f : Fin n → Form n R) (i : Fin n) (r : R) :
    macaulayResN d hd (fun j => if j = i then C r * f j else f j) =
      r ^ (∏ j ∈ univ.erase i, d j) * macaulayResN d hd f :=
  quotient_scale hd (determinant_formula hd) f i r

theorem macaulay_binary {d : Fin 2 → ℕ} (hd : ∀ i, 0 < d i)
    {f : Fin 2 → Form 2 R} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    macaulayResN d hd f =
      (Polynomial.sylvester (binaryChart (f 0)) (binaryChart (f 1)) (d 0) (d 1)).det :=
  quotient_binary hd (determinant_formula hd) hf

theorem macaulay_ternary {d : Fin 3 → ℕ} (hd : ∀ i, 0 < d i) (f : Fin 3 → Form 3 R) :
    macaulayResN d hd f = Resultants.macaulayRes d hd f :=
  quotient_ternary hd (determinant_formula hd) f

end AlgebraicLifting.Macaulay
