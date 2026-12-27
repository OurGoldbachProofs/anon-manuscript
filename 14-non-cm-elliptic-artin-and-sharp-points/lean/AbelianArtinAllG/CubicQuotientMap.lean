import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.CubicQuotientMap

variable {K : Type} [Field K]

def cubic (a b x : K) := 4*x^3+(a*x+b)^2

def imageX (a b x : K) := x+a*b/x+b^2/x^2

def slope (a b x : K) := 1-a*b/x^2-2*b^2/x^3

def target (a b X : K) := 4*(X^3-5*a*b*X-b*(a^3+7*b))+(a*X+b)^2

theorem differential_identity (a b x : K) (hx : x ≠ 0) :
    cubic a b x * slope a b x ^ 2 = target a b (imageX a b x) := by
  unfold cubic slope target imageX
  field_simp
  ring

theorem ordinate (a b x y Y : K) (hx : x ≠ 0)
    (onCurve : y^2+a*x*y+b*y=x^3)
    (dh : 2*Y+a*imageX a b x+b = slope a b x*(2*y+a*x+b)) :
    (2*Y+a*imageX a b x+b)^2 = target a b (imageX a b x) := by
  have eq : (2*y+a*x+b)^2 = cubic a b x := by
    unfold cubic
    linear_combination 4 * onCurve
  rw [dh, mul_pow, eq, mul_comm, differential_identity a b x hx]

theorem quotient_equation (a b x y Y : K) (hx : x ≠ 0) (four : (4:K) ≠ 0)
    (onCurve : y^2+a*x*y+b*y=x^3)
    (dh : 2*Y+a*imageX a b x+b = slope a b x*(2*y+a*x+b)) :
    Y^2+a*imageX a b x*Y+b*Y =
      imageX a b x^3-5*a*b*imageX a b x-b*(a^3+7*b) := by
  have h := ordinate a b x y Y hx onCurve dh
  unfold target at h
  apply mul_left_cancel₀ four
  linear_combination h

def disc (u v w z : K) := -u^2*z - 8*v^3 - 27*w^2 + 9*u*v*w

theorem source_discriminant (a b : K) :
    disc (a^2) (a*b) (b^2) 0 = b^3*(a^3-27*b) := by
  unfold disc
  ring

theorem target_discriminant (a b : K) :
    let c := -5*a*b
    let d := -b*(a^3+7*b)
    disc (a^2) (a*b+2*c) (b^2+4*d) (a^2*d-a*b*c-c^2) =
      b*(a^3-27*b)^3 := by
  dsimp [disc]
  ring

theorem translated_model (x y : ℚ) :
    let u := x+2074177
    let v := y+1517518911-2495*x
    v^2+u*v+v-(u^3-u^2-20482703454722*u+35867222452706963969) =
      y^2-4989*x*y+3037112000*y-x^3 := by
  dsimp
  ring

theorem ramification_factors :
    (3037112000:ℕ)=2^6*5^3*13*19*29*53 ∧
    (206178837669:ℕ)=3^5*7^4*193*1831 := by decide

end AbelianArtinAllG.CubicQuotientMap

#print axioms AbelianArtinAllG.CubicQuotientMap.differential_identity
#print axioms AbelianArtinAllG.CubicQuotientMap.ordinate
#print axioms AbelianArtinAllG.CubicQuotientMap.quotient_equation
#print axioms AbelianArtinAllG.CubicQuotientMap.source_discriminant
#print axioms AbelianArtinAllG.CubicQuotientMap.target_discriminant
#print axioms AbelianArtinAllG.CubicQuotientMap.translated_model
#print axioms AbelianArtinAllG.CubicQuotientMap.ramification_factors
