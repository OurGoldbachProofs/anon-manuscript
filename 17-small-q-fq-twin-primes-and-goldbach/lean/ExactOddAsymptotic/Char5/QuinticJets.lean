import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticJets

variable {k : Type*} [Field k]

/-- Coefficients of a differential equation after dividing by its unit leading factor. -/
structure Coefficients (K : Type*) where
  constant : K → K
  linear : K → K → K
  quadratic : K → K → K → K
  cubic : K → K → K → K → K

def solves (b : Coefficients k) (x : k) (y : k × k × k × k) : Prop :=
  y.1 = b.constant x ∧
  2 * y.2.1 = b.linear x y.1 ∧
  3 * y.2.2.1 = b.quadratic x y.1 y.2.1 ∧
  4 * y.2.2.2 = b.cubic x y.1 y.2.1 y.2.2.1

theorem jet_unique (b : Coefficients k) (x : k)
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) (h₄ : (4 : k) ≠ 0) :
    ∃! y, solves b x y := by
  let a := b.constant x
  let c := b.linear x a / 2
  let d := b.quadratic x a c / 3
  let e := b.cubic x a c d / 4
  have hc : 2 * c = b.linear x a := mul_div_cancel₀ _ h₂
  have hd : 3 * d = b.quadratic x a c := mul_div_cancel₀ _ h₃
  have he : 4 * e = b.cubic x a c d := mul_div_cancel₀ _ h₄
  refine ⟨(a,c,d,e), ⟨rfl,hc,hd,he⟩, ?_⟩
  rintro ⟨u,v,w,z⟩ ⟨hu,hv,hw,hz⟩
  change u = a at hu
  subst u
  have hv' : v = c := mul_left_cancel₀ h₂ (hv.trans hc.symm)
  subst v
  have hw' : w = d := mul_left_cancel₀ h₃ (hw.trans hd.symm)
  subst w
  have hz' : z = e := mul_left_cancel₀ h₄ (hz.trans he.symm)
  subst z
  rfl

theorem one_jet (a b c d x : k) (hd : d ≠ 0) :
    ∃! y : k, a + b*x + c*x^2 - d*y = 0 := by
  refine ⟨(a + b*x + c*x^2) / d, ?_, ?_⟩
  · dsimp only
    rw [mul_div_cancel₀ _ hd, sub_self]
  · intro y hy
    exact mul_left_cancel₀ hd ((sub_eq_zero.mp hy).symm.trans (mul_div_cancel₀ _ hd).symm)

theorem unit_lines (a b x y : k) (ha : a ≠ 0)
    (h : a * x^5 = b * y^5) (hy : y ≠ 0) :
    b / a = (x / y)^5 := by
  rw [div_pow, div_eq_div_iff ha (pow_ne_zero 5 hy), mul_comm (x^5)]
  exact h.symm

def diff (f : k → k) (h x : k) : k := f (x+h) - f x

theorem fourth_difference (x r d q i j u v : k) :
    diff (diff (diff (diff (fun z => d * (r + q^5*z)^4) i) j) u) v x =
      24 * d * q^20 * i*j*u*v := by
  unfold diff
  ring

end ExactOddAsymptotic.Char5.QuinticJets
