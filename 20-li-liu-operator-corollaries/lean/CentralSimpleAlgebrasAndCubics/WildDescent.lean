import CentralSimpleAlgebrasAndCubics.WildDescentRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

noncomputable section

namespace Ramified

def form (x y z : LocalE 3) : LocalE 3 :=
  x^3 + (-2*prime)*y^3 + (-2*prime)^2*z^3 - 3*(-2*prime)*x*y*z

theorem divide_coordinates (Z x y z t : LocalE 3) (e : form x y z = Z*(prime*t)^3) :
    ∃ X Y U : LocalE 3, form X Y U = Z*t^3 := by
  have := localThreeDomain
  unfold form at e
  have hx : rho x = 0 := by
    simpa [rho_prime] using congrArg rho e
  obtain ⟨X,rfl⟩ := divide hx
  have e1 : prime^2*X^3 - 2*y^3 + 4*prime*z^3 + 6*prime*X*y*z = Z*prime^2*t^3 := by
    apply mul_left_cancel₀ prime_ne
    linear_combination e
  have hy : rho y = 0 := by
    have h2 : (2:ZMod 3) ≠ 0 := by decide
    simpa [rho_prime,map_ofNat,h2] using congrArg rho e1
  obtain ⟨Y,rfl⟩ := divide hy
  have e2 : prime*X^3 - 2*prime^2*Y^3 + 4*z^3 + 6*prime*X*Y*z = Z*prime*t^3 := by
    apply mul_left_cancel₀ prime_ne
    linear_combination e1
  have hu : rho z = 0 := by
    have h4 : (4:ZMod 3) ≠ 0 := by decide
    simpa [rho_prime,map_ofNat,h4] using congrArg rho e2
  obtain ⟨U,rfl⟩ := divide hu
  refine ⟨X,Y,U,?_⟩
  apply mul_left_cancel₀ prime_ne
  unfold form
  linear_combination e2

theorem descent (Z x y z t : LocalE 3) (ht : t ≠ 0) (e : form x y z = Z*t^3) :
    ∃ X Y U T : LocalE 3, rho T ≠ 0 ∧ form X Y U = Z*T^3 := by
  by_cases h : rho t = 0
  · obtain ⟨s,hs⟩ := divide h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs ht; exact ht hs
    rw [hs] at e
    obtain ⟨X,Y,U,he⟩ := divide_coordinates _ _ _ _ _ e
    exact descent Z X Y U s hs0 he
  · exact ⟨x,y,z,t,h,e⟩
termination_by t.norm.valuation
decreasing_by rw [hs]; exact measure_step hs0

end Ramified

theorem wild_descent (Z x y z t : LocalE 3) (ht : t ≠ 0)
    (e : x^3 + (-2*(1+2*QuadraticAlgebra.omega))*y^3 + (-2*(1+2*QuadraticAlgebra.omega))^2*z^3 -
      3*(-2*(1+2*QuadraticAlgebra.omega))*x*y*z = Z*t^3) :
    ∃ X Y U T : LocalE 3, PadicInt.toZMod T.re + PadicInt.toZMod T.im ≠ 0 ∧
      X^3 + (-2*(1+2*QuadraticAlgebra.omega))*Y^3 + (-2*(1+2*QuadraticAlgebra.omega))^2*U^3 -
        3*(-2*(1+2*QuadraticAlgebra.omega))*X*Y*U = Z*T^3 :=
  Ramified.descent Z x y z t ht e

end

end Cubic
end CentralSimpleAlgebrasAndCubics

