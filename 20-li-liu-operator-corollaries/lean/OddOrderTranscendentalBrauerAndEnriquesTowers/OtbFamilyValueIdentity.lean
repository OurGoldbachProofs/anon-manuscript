import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyValueMultiplicity
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

def residual (Y T W : E) : E := Y-w*T-W

def cofactor (Y T W : E) : E := (Y-w*T)^2+(Y-w*T)*W+W^2

theorem difference (Y T : E) :
    (Y-w*T)^3 - (Y-w^2*T)^3 = -(2+w)^3*Y*T*(Y+T) := by
  have h : (2+w)^3 = 3*(w-w^2) := by apply QuadraticAlgebra.ext <;> decide
  calc
    _ = (w^6-w^3)*T^3 + 3*(w^2-w)*Y^2*T + 3*(w^2-w^4)*Y*T^2 := by ring
    _ = _ := by
      rw [show w^6 = 1 by rw [show 6 = 3*2 from rfl,pow_mul,w_cube,one_pow],
        show w^4 = w by rw [show 4 = 3+1 from rfl,pow_succ,w_cube,one_mul],w_cube,h]
      ring

def mixed (v y z t : ℤ) : E := (2+w)*v*y*z*t

def value (M u v y z t : ℤ) : E :=
  residual ((M:E)^2*y^3) ((u:E)*t^3) (mixed v y z t)

def partner (M u v y z t : ℤ) : E :=
  cofactor ((M:E)^2*y^3) ((u:E)*t^3) (mixed v y z t)

def conjugateTerm (M u y t : ℤ) : E := (M:E)^2*y^3 - w^2*((u:E)*t^3)

def scalarTerm (x y t : ℤ) : E := (2+w)*x*y*t

theorem factorization {M D x y z t u v : ℤ}
    (he : x^3 + M^2*y^3 + D*z^3 + u*t^3 = 0) (hv : v^3 = M^2*u*D) :
    value M u v y z t * partner M u v y z t =
      conjugateTerm M u y t ^ 3 + (M:E)^2*u * scalarTerm x y t ^ 3 := by
  have he' : (x:E)^3 + (M:E)^2*y^3 + (D:E)*z^3 + (u:E)*t^3 = 0 := by exact_mod_cast he
  have hv' : (v:E)^3 = (M:E)^2*u*D := by exact_mod_cast hv
  unfold value residual partner cofactor conjugateTerm mixed scalarTerm
  linear_combination difference ((M:E)^2*y^3) ((u:E)*t^3) -
    (2+w)^3*(y:E)^3*z^3*t^3 * hv' - (2+w)^3*(M:E)^2*u*y^3*t^3 * he'

theorem no_cube_partner {K : Type*} [Field K] {a d v : K} (ha : a ≠ 0) (hv : v^3 = a*d)
    (hd : ¬∃ c : K, c^3 = d) : ¬∃ c : K, c^3 = a := by
  rintro ⟨c,hc⟩
  apply hd
  exact ⟨v/c, by rw [div_pow,hc,hv,mul_comm, mul_div_cancel_right₀ _ ha]⟩

theorem common_zero {K : Type*} [Field K] {r Y T W : K} (hr : IsPrimitiveRoot r 3)
    (h3 : (3 : K) ≠ 0) (hf : Y-r*T-W=0) (hh : (Y-r*T)^2+(Y-r*T)*W+W^2=0)
    (hr' : Y-r^2*T=0) : Y = 0 ∧ T = 0 := by
  have hw : W = 0 := by
    rw [sub_eq_zero.mp hf] at hh
    have h : (3:K)*W^2=0 := by linear_combination hh
    simpa using (mul_eq_zero.mp h).resolve_left h3
  rw [hw,sub_zero] at hf
  have h : (r^1-r^2)*T = 0 := by linear_combination hr' - hf
  have hn : r^1 ≠ r^2 := fun e => (by decide : (1:ℕ) ≠ 2) (hr.pow_inj (by decide) (by decide) e)
  have ht := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨by simpa [ht] using hf, ht⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
