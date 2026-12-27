import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

-- The four stars of a tetrahedron, with the variables arranged in opposite edge pairs.
def starWord : Fin 4 → Fin 3 → Bool :=
  ![![false,false,false],![false,true,true],![true,false,true],![true,true,false]]

theorem noComplement :
    ¬ ∃ u v : Fin 4, ∀ j : Fin 3, starWord u j ≠ starWord v j := by decide +kernel

noncomputable def stars (a b c d e f : ℝ) : ℝ := a*c*e + a*d*f + b*c*f + b*d*e

theorem squareLower (x y : ℝ) : 4 * (x*y) ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

theorem fourthLower (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    256 * (x*y*z*t) ≤ (x+y+z+t)^4 := by
  have h₁ := mul_le_mul (squareLower x y) (squareLower z t)
    (mul_nonneg (by norm_num) (mul_nonneg hz ht)) (sq_nonneg _)
  have h₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg (add_nonneg hx hy) (add_nonneg hz ht))) (squareLower (x+y) (z+t)) 2
  linarith only [h₁,h₂]

theorem starCapacity (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    16 * (a*b*c*d*e*f) ≤ stars a b c d e f ^ 2 := by
  have hu := fourthLower (a*c*e) (a*d*f) (b*c*f) (b*d*e)
    (mul_nonneg (mul_nonneg ha hc) he) (mul_nonneg (mul_nonneg ha hd) hf)
    (mul_nonneg (mul_nonneg hb hc) hf) (mul_nonneg (mul_nonneg hb hd) he)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  unfold stars
  linarith only [hu]

theorem starSharp : stars 1 1 1 1 1 1 ^ 2 = 16 := by norm_num [stars]

end RotaLorentzianAndAbsorption
