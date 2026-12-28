import ZariskiCancellationCharZeroDimThree.ZczENaturality
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem exp_eval_zero {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    Polynomial.eval 0 (φ a) = a :=
  DFunLike.congr_fun (expPoint_zero h (AlgHom.id k A)) a

/-- Differentiate the orbit polynomial in its parameter, then specialize at the identity. -/
def expTangentLinear (φ : A →ₐ[k] Polynomial A) : A →ₗ[k] A where
  toFun a := Polynomial.eval 0 (Polynomial.derivative (φ a))
  map_add' a b := by rw [map_add, map_add, Polynomial.eval_add]
  map_smul' r a := by
    rw [map_smul, Polynomial.derivative_smul, ← Polynomial.coeff_zero_eq_eval_zero,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_zero_eq_eval_zero]
    rfl

def expTangent {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) : Derivation k A A :=
  Derivation.mk' (expTangentLinear φ) (by
    intro a b
    change Polynomial.eval 0 (Polynomial.derivative (φ (a*b))) =
      a • Polynomial.eval 0 (Polynomial.derivative (φ b)) +
      b • Polynomial.eval 0 (Polynomial.derivative (φ a))
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, exp_eval_zero h, exp_eval_zero h, smul_eq_mul, smul_eq_mul,
      add_comm, mul_comm (Polynomial.eval 0 (Polynomial.derivative (φ a))) b])

theorem expTangent_apply {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    expTangent h a = Polynomial.eval 0 (Polynomial.derivative (φ a)) := rfl

theorem expTangent_coefficient {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    expTangent h a = (φ a).coeff 1 := by
  rw [expTangent_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

theorem expTangent_kills_fixed {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    {a : A} (ha : a ∈ expFixed φ) : expTangent h a = 0 := by
  rw [expTangent_apply, (mem_expFixed φ a).mp ha, Polynomial.derivative_C, Polynomial.eval_zero]

end ZariskiCancellationCharZeroDimThree
