import AlgebraicLifting.MultiResV8.Hyperdet
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Data.ZMod.Basic

/-! A characteristic-two obstruction to rational singular points over an imperfect field. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

variable {K : Type} [Field K]

def inseparable (t : K) : Tensor K := ![1,!![0,t;1,0]]

theorem no_rational_singularity (h : (2 : K) = 0) {t : K} (ht : ∀ z : K, z ^ 2 ≠ t) :
    Det (inseparable t) = 0 ∧ ¬ Singular (inseparable t) := by
  have h₄ : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by norm_num,h,zero_mul]
  refine ⟨by simp [Det,inseparable,pair_formula,h₄],?_⟩
  intro hs
  obtain ⟨_,x,hx,he⟩ := (hyperdet_even _ h).mp hs
  have he' : x 0 ^ 2 = t * x 1 ^ 2 := by
    rw [det_pencil] at he
    simp [inseparable,pair_formula,det_fin_two] at he
    linear_combination he
  by_cases h1 : x 1 = 0
  · rw [h1,zero_pow (by decide : 2 ≠ 0),mul_zero,sq_eq_zero_iff] at he'
    exact hx (by funext i; fin_cases i; exact he'; exact h1)
  apply ht (x 0 / x 1)
  rw [div_pow,div_eq_iff (pow_ne_zero _ h1),he']

theorem even_counterexample :
    Det (inseparable (RatFunc.X : RatFunc (ZMod 2))) = 0 ∧
    ¬ Singular (inseparable (RatFunc.X : RatFunc (ZMod 2))) := by
  refine no_rational_singularity _root_.CharTwo.two_eq_zero ?_
  intro z hz
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hz
    exact RatFunc.X_ne_zero hz.symm
  have he := congrArg RatFunc.intDegree hz
  rw [pow_two,RatFunc.intDegree_mul hn hn,RatFunc.intDegree_X] at he
  omega

end AlgebraicLifting.MultiResV8.Cayley
