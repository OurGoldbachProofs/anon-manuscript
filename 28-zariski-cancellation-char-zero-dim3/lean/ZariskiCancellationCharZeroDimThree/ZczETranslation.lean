import ZariskiCancellationCharZeroDimThree.ZczEInvariants
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

variable [DecidableEq σ]

/-- Translate one variable by the formal parameter. -/
def expTranslate (k : Type u) [CommRing k] (i : σ) :
    MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
  MvPolynomial.aeval fun j => Polynomial.C (MvPolynomial.X j) +
    if j = i then Polynomial.X else 0

theorem expTranslate_X (i j : σ) :
    expTranslate k i (MvPolynomial.X j) =
      Polynomial.C (MvPolynomial.X j) + if j = i then Polynomial.X else 0 :=
  MvPolynomial.aeval_X _ _

theorem expTranslate_point (i j : σ) {R : Type (max u v)} [CommRing R] [Algebra k R]
    (f : MvPolynomial σ k →ₐ[k] R) (t : R) :
    expPoint (expTranslate k i) f t (MvPolynomial.X j) =
      f (MvPolynomial.X j) + if j = i then t else 0 := by
  by_cases h : j = i <;> simp [expPoint, expTranslate_X, h]

theorem expTranslate_isExpMap (k : Type u) [CommRing k] (i : σ) :
    IsExpMap (expTranslate k i) := by
  intro R _ _ f
  constructor
  · apply MvPolynomial.algHom_ext
    intro j
    simp [expTranslate_point]
  · intro s t
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [expTranslate_point, h, add_assoc]

theorem expTranslate_fixes {i j : σ} (h : j ≠ i) :
    MvPolynomial.X j ∈ expFixed (expTranslate k i) := by
  rw [mem_expFixed, expTranslate_X, ite_eq_right h, add_zero]

theorem expTranslate_moves [Nontrivial k] (i : σ) :
    MvPolynomial.X i ∉ expFixed (expTranslate k i) := by
  simp [mem_expFixed, expTranslate_X]

theorem expTranslate_nonconstant [Nontrivial k] (i : σ) :
    expTranslate k i ≠ Polynomial.CAlgHom := by
  intro h
  exact expTranslate_moves (k := k) i (by rw [h]; rfl)

end ZariskiCancellationCharZeroDimThree
