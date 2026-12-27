import CentralSimpleAlgebrasAndCubics.CasselsPadic
import CentralSimpleAlgebrasAndCubics.EisenWildUnits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

open Eisen

/-! Reduce integral norm equations over the ramified quadratic ring modulo nine.
A unit cube contributes zero to the cubic character. -/

noncomputable def wildLift (x : LocalE 3) : E := ⟨approx 2 x.re,approx 2 x.im⟩

lemma wildLift_eq (x : LocalE 3) (y : E) :
    ninth (wildLift x) = ninth y ↔
      PadicInt.toZModPow 2 x.re = (y.re : ZMod (3^2)) ∧
      PadicInt.toZModPow 2 x.im = (y.im : ZMod (3^2)) := by
  have h (a : ℤ) : (9:ℤ) ∣ a ↔ (a : ZMod (3^2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a (3^2)).symm
  rw [ninth_eq,h,h,Int.cast_sub,Int.cast_sub,sub_eq_zero,sub_eq_zero]
  simp only [wildLift,approx_cast]

lemma wildCast (x : ℤ_[3]) : (approx 2 x : ZMod 9) = PadicInt.toZModPow 2 x :=
  approx_cast 2 x

noncomputable def wildReduction : LocalE 3 →+* Wild.Residues where
  toFun x := ninth (wildLift x)
  map_zero' := by rw [← map_zero ninth,wildLift_eq]; simp
  map_one' := by
    rw [← map_one ninth,wildLift_eq]
    simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    rw [← map_add,wildLift_eq]
    simp [wildLift]
    simp only [wildCast,and_self]
  map_mul' x y := by
    rw [← map_mul,wildLift_eq]
    simp [wildLift]
    simp only [wildCast,and_self]

lemma wildReduction_omega : wildReduction QuadraticAlgebra.omega = ninth w := by
  change ninth (wildLift _) = _
  rw [wildLift_eq]
  simp [w]

lemma wildLift_unit (t : LocalE 3)
    (ht : PadicInt.toZMod t.re + PadicInt.toZMod t.im ≠ 0) :
    ramified (wildLift t) ≠ 0 := by
  rw [close_mod (by decide) (approx_cast 2 t.re).symm,
    close_mod (by decide) (approx_cast 2 t.im).symm] at ht
  rw [ramified_apply]
  exact ht

lemma wild_cube (x : E) (hx : ramified x ≠ 0) : Wild.character (x^3) = 0 := by
  rw [pow_succ,sq,Wild.character_mul (by rw [map_mul]; exact mul_ne_zero hx hx) hx,
    Wild.character_mul hx hx]
  exact (show ∀ i : ZMod 3, i+i+i=0 by decide) _

theorem wild_integral (Z x y z t : LocalE 3) (hr : (9:ℤ_[3]) ∣ Z.re) (hi : IsUnit Z.im)
    (ht : PadicInt.toZMod t.re + PadicInt.toZMod t.im ≠ 0)
    (e : x^3 + (-2*(1+2*QuadraticAlgebra.omega))*y^3 +
      (-2*(1+2*QuadraticAlgebra.omega))^2*z^3 -
      3*(-2*(1+2*QuadraticAlgebra.omega))*x*y*z = Z*t^3) : False := by
  have ha : (9:ℤ) ∣ (wildLift Z).re := by
    change (9:ℤ) ∣ approx 2 Z.re
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    change (approx 2 Z.re : ZMod (3^2)) = 0
    obtain ⟨a,ha⟩ := hr
    rw [approx_cast,ha,map_mul,map_ofNat,show (9 : ZMod (3^2)) = 0 from rfl,zero_mul]
  have hb : ¬ (3:ℤ) ∣ (wildLift Z).im := approx_unit (n:=2) (by decide) hi
  obtain ⟨hu,hc⟩ := Wild.chart_one _ ha hb
  have hv := wildLift_unit t ht
  have hw : ramified (wildLift t ^ 3) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hv
  have he : ninth (wildLift Z * wildLift t ^ 3) =
      ninth (Wild.N (wildLift x) (wildLift y) (wildLift z)) := by
    have h := congrArg wildReduction e.symm
    simp only [map_mul,map_pow,map_add,map_sub,map_neg,map_one,map_ofNat,wildReduction_omega] at h
    simp only [Wild.N,Wild.d,map_mul,map_pow,map_add,map_sub,map_neg,map_one,map_ofNat]
    simp only [mul_assoc] at h ⊢
    exact h
  have hn := (Wild.kernel _ (by rw [map_mul]; exact mul_ne_zero hu hw)).mpr
    ⟨wildLift x,wildLift y,wildLift z,he⟩
  rw [Wild.character_mul hu hw,hc,wild_cube _ hv,add_zero] at hn
  exact one_ne_zero hn

end Cubic
end CentralSimpleAlgebrasAndCubics
