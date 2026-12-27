import CentralSimpleAlgebrasAndCubics.WildIntegral
import CentralSimpleAlgebrasAndCubics.WildDescent
import CentralSimpleAlgebrasAndCubics.CyclicIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Cyclic Window

noncomputable section
attribute [local instance] localThreeDomain

/-- The field of fractions of the Eisenstein quadratic ring over the 3-adic integers. -/
abbrev WildField := FractionRing (LocalE 3)

def embedThree := algebraMap (LocalE 3) WildField

def wildRoot : WildField := embedThree QuadraticAlgebra.omega

lemma wildRoot_quad : wildRoot^2+wildRoot+1 = 0 := by
  have h : (QuadraticAlgebra.omega : LocalE 3)^2 + QuadraticAlgebra.omega + 1=0 := by
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_add,neg_smul,neg_smul,one_smul,one_smul]
    ring
  simpa only [map_pow,map_add,map_one,map_zero,wildRoot] using congrArg embedThree h

lemma wildRoot_primitive : IsPrimitiveRoot wildRoot 3 := by
  have h : wildRoot^3=1 := by linear_combination (wildRoot-1)*wildRoot_quad
  have hn : wildRoot ≠ 1 := by
    intro e
    have eq := wildRoot_quad
    rw [e] at eq
    norm_num at eq
  have hpr := IsPrimitiveRoot.orderOf wildRoot
  rwa [orderOf_eq_prime h hn] at hpr

lemma wild_scale :
    embedThree (-2*(1+2*QuadraticAlgebra.omega)) * (-(1+2*wildRoot))^3 = 18 := by
  have h : (1+2*wildRoot)^2 = -3 := by linear_combination 4*wildRoot_quad
  rw [map_mul,map_neg,map_ofNat,map_add,map_one,map_mul,map_ofNat]
  change -2*(1+2*wildRoot)*(-(1+2*wildRoot))^3 = 18
  linear_combination 2*((1+2*wildRoot)^2-3)*h

lemma wild_nonzero (Z : LocalE 3) (hi : IsUnit Z.im) : Z ≠ 0 := by
  rintro rfl
  exact hi.ne_zero rfl

theorem wild_nonsplit (Z : LocalE 3) (hr : (9:ℤ_[3]) ∣ Z.re) (hi : IsUnit Z.im) :
    ¬Nonempty (Symbol 18 (embedThree Z) wildRoot ≃ₐ[WildField] Mat WildField) := by
  intro h
  obtain ⟨x,y,z,t,ht,e⟩ := integral_norm_of_split (b := Z) (d := -2*(1+2*QuadraticAlgebra.omega))
    (by norm_num : (18:WildField) ≠ 0) (wild_nonzero Z hi) wildRoot_primitive wild_scale h
  obtain ⟨X,Y,U,T,hT,hE⟩ := wild_descent _ _ _ _ _ ht e
  exact wild_integral _ X Y U T hr hi hT hE

theorem cassels_period_three (P : LocalPoint 3 5 9 10 12) :
    ∃ Z : LocalE 3, localChart P = (1+2*QuadraticAlgebra.omega)*Z ∧
      ∃ A : CSA.{0,0} WildField,
        Nonempty (A ≃ₐ[WildField] Symbol 18 (embedThree Z) wildRoot) ∧
        HasPeriod A 3 ∧ HasIndex (br A) 3 := by
  obtain ⟨Z,hZ,_,hr,hi⟩ := local_chart_three P
  have ha : (18:WildField) ≠ 0 := by norm_num
  have hb : embedThree Z ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp (wild_nonzero Z hi)
  refine ⟨Z,hZ,symbolCSA ha hb wildRoot_primitive,⟨AlgEquiv.refl⟩,?_⟩
  exact period_index_three ha hb wildRoot_primitive (wild_nonsplit Z hr hi)

end
end Cubic
end CentralSimpleAlgebrasAndCubics
