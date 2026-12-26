import AlgebraicLifting.Macaulay.Matrix
import AlgebraicLifting.Resultants.GenericRegular

/-! Translating any one coefficient preserves every other equation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Finset
open Resultants (adjoinOne old_mem new_mem mem_adjoinOne cancel_exchange cancel_swap
  cancellable cancellable_pow stable stable_bot stable_adjoin translate_cancel)

variable {n : ℕ}

section Coordinates
variable {R : Type*} [CommRing R]

def moveCoordinate (i : Fin n) : Form n R →+* Polynomial (Form n R) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) +
    if i = j then Polynomial.X else 0)

theorem moveCoordinate_other {i j : Fin n} (h : i ≠ j) :
    moveCoordinate i (X j : Form n R) = Polynomial.C (X j) := by
  simp [moveCoordinate,h]

theorem coordinate_cancel {I : Ideal (Form n R)} {i : Fin n}
    (hI : stable I (moveCoordinate i)) : cancellable I (X i) := by
  apply translate_cancel (a := 1) hI
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [moveCoordinate,Polynomial.coe_evalRingHom]
    intro j
    by_cases h : i = j <;> simp [moveCoordinate,h,Polynomial.coe_evalRingHom]
  · simp [moveCoordinate]
  intro p hp
  simpa using hp

end Coordinates

variable {d : Fin n → ℕ}

def markedIndex (d : Fin n → ℕ) (i k : Fin n) : CoefIndex d :=
  ⟨i, Finsupp.single k (d i), by simp [mem_layers]⟩

def moveCoefficient (d : Fin n → ℕ) (i k : Fin n) :
    Form n (CoefRing d) →+* Polynomial (Form n (CoefRing d)) :=
  eval₂Hom (eval₂Hom (Int.castRingHom _) (fun s : CoefIndex d =>
    Polynomial.C (C (X s)) + if s = markedIndex d i k then Polynomial.X else 0))
    (fun j => Polynomial.C (X j))

theorem moveCoefficient_X (d : Fin n → ℕ) (i k j : Fin n) :
    moveCoefficient d i k (X j) = Polynomial.C (X j) := by
  rw [moveCoefficient,eval₂Hom_X']

theorem moveCoefficient_eval (d : Fin n → ℕ) (i k : Fin n) :
    (Polynomial.evalRingHom 0).comp (moveCoefficient d i k) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    intro s
    by_cases h : s = markedIndex d i k <;>
      simp [moveCoefficient,Polynomial.coe_evalRingHom,h]
  intro j
  simp [moveCoefficient_X,Polynomial.coe_evalRingHom]

theorem translate_generic (d : Fin n → ℕ) (i k j : Fin n) :
    moveCoefficient d i k (genericForm d j) = Polynomial.C (genericForm d j) +
      if i = j then Polynomial.X * Polynomial.C ((X k : Form n (CoefRing d)) ^ d j) else 0 := by
  classical
  simp only [genericForm,expandLayer,moveCoefficient,map_sum,eval₂Hom_C,eval₂Hom_X',
    monomial_eq,map_mul,map_finsuppProd,map_pow,add_mul,sum_add_distrib]
  congr 1
  by_cases h : i = j
  · subst j
    let a : Layer n (d i) 0 := (markedIndex d i k).2
    have hi (s : Layer n (d i) 0) :
        ((⟨i,s⟩ : CoefIndex d) = markedIndex d i k) ↔ s = a := by
      change Sigma.mk i s = (Sigma.mk i a : CoefIndex d) ↔ _
      simp
    simp only [hi, ite_mul,zero_mul, sum_ite_eq',mem_univ,↓reduceIte]
    simp only [a,markedIndex]
    rw [Finsupp.prod_single_index]
    exact pow_zero _
  have hi (s : Layer n (d j) 0) : (⟨j,s⟩ : CoefIndex d) ≠ markedIndex d i k :=
    fun e => h (congrArg Sigma.fst e).symm
  simp [hi,h]

theorem moveCoefficient_other (d : Fin n → ℕ) {i j : Fin n} (k : Fin n) (h : i ≠ j) :
    moveCoefficient d i k (genericForm d j) = Polynomial.C (genericForm d j) := by
  simp [translate_generic,h]

theorem generic_cancel {I : Ideal (Form n (CoefRing d))} {i k : Fin n}
    (hx : cancellable I (X k)) (hI : stable I (moveCoefficient d i k)) :
    cancellable I (genericForm d i) := by
  apply translate_cancel hI (moveCoefficient_eval _ _ _) _ (cancellable_pow hx (d i))
  rw [translate_generic,ite_eq_left rfl,Polynomial.coeff_add,Polynomial.coeff_X_mul]
  simp only [Polynomial.coeff_C, one_ne_zero,↓reduceIte,zero_add]


end AlgebraicLifting.Macaulay
