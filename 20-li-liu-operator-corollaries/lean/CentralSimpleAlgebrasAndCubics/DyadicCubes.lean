import CentralSimpleAlgebrasAndCubics.CubicCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

open Polynomial

lemma dyadic_slope (a b : ℤ_[2]) (ha : PadicInt.toZMod a=1) (hb : PadicInt.toZMod b=0) :
    ∃ t : ℤ_[2], PadicInt.toZMod t=0 ∧ a*(3*t-3*t^2)=b*(1+t^3-3*t^2) := by
  let f : Polynomial ℤ_[2] :=
    C a * (3*X-3*X^2) - C b * (1+X^3-3*X^2)
  have hf (x : ℤ_[2]) : f.aeval x = a*(3*x-3*x^2)-b*(1+x^3-3*x^2) := by
    simp [f]
  have hd : f.derivative.aeval (0:ℤ_[2]) = a*3 := by
    simp [f,derivative_pow,map_ofNat]
  have hu : IsUnit (a*3) := by
    by_contra h
    have hh := mod_zero.mpr h
    rw [map_mul,ha,one_mul,map_ofNat] at hh
    exact (by decide : (3:ZMod 2) ≠ 0) hh
  have e : ‖f.aeval (0:ℤ_[2])‖ < ‖f.derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [hf,hd,PadicInt.isUnit_iff.mp hu,one_pow,← PadicInt.not_isUnit_iff,← mod_zero]
    simp [hb]
  obtain ⟨t,ht,h,_⟩ := hensels_lemma (F:=f) (a:=0) e
  rw [sub_zero,hd,PadicInt.isUnit_iff.mp hu,← PadicInt.not_isUnit_iff,← mod_zero] at h
  rw [hf,sub_eq_zero] at ht
  exact ⟨t,h,ht⟩

theorem dyadic_cube (Z : LocalE 2) (ha : PadicInt.toZMod Z.re=1)
    (hb : PadicInt.toZMod Z.im=0) : ∃ c : LocalE 2, c^3=Z := by
  obtain ⟨t,ht,e⟩ := dyadic_slope _ _ ha hb
  let A := 1+t^3-3*t^2
  have he : PadicInt.toZMod A = 1 := by simp [A,ht]
  obtain ⟨s,hs⟩ := smooth_lift (a := A) (b := -Z.re) (by decide)
    (he.trans_ne one_ne_zero) (by rw [map_add,he,map_neg,ha,add_neg_cancel])
  rw [← sub_eq_add_neg,sub_eq_zero] at hs
  have hA : A ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at he;exact he)
  have hi : s^3*(3*t-3*t^2)=Z.im := by
    apply mul_left_cancel₀ hA
    rw [← mul_assoc,hs,e,mul_comm Z.im]
  refine ⟨⟨s,s*t⟩,?_⟩
  unfold A at hs
  apply QuadraticAlgebra.ext <;> simp [pow_succ]
  · linear_combination hs
  · linear_combination hi

theorem chart_cube_two (P : LocalPoint 2 5 9 10 12) :
    ∃ c : LocalE 2, c^3=localChart P := by
  obtain ⟨ha,hb,_⟩ := local_chart_two P
  exact dyadic_cube _ ha hb

noncomputable def familyDyadic {L : List ℕ} (P : FamilyPoint L 2) : LocalE 2 :=
  let A := (L.prod:ℤ_[2])^2*P.y^3
  let B := (fourth L:ℤ_[2])*P.t^3
  let C := (2:ℤ_[2])*L.prod*P.y*P.z*P.t
  ⟨A-2*C,-B-C⟩

theorem family_cube_two {L : List ℕ} (h : Places L) (hk : ¬3 ∣ L.length)
    (P : FamilyPoint L 2) : ∃ c : LocalE 2, c^3 = familyDyadic P := by
  have hv : (2:ℤ) ∣ fourth L := by
    rcases fourth_cases hk with ⟨_,hu⟩|⟨_,hu⟩
    · rw [hu]
      decide
    rw [hu]
  have hu : (fourth L:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
  have hm : ¬(2:ℤ) ∣ (L.prod:ℤ)*approx 3 P.y :=
    leading_two h hk (by simpa only [Nat.cast_ofNat] using P.primitive (n := 3) (by decide))
      (by simpa only [Nat.cast_ofNat,one_mul] using P.congruence 3)
  have h1 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  rw [Int.cast_mul,Int.cast_natCast,residue_of_approx] at h1
  obtain ⟨hM,hy⟩ := mul_ne_zero_iff.mp h1
  have u : ∀ x : ZMod 2, x ≠ 0 → x=1 := by decide
  apply dyadic_cube <;> simp only [familyDyadic,map_sub,map_pow,map_mul,map_natCast,
    map_intCast,map_neg,map_ofNat,hu,u _ hM,u _ hy,show (2:ZMod 2)=0 from rfl] <;> norm_num

end Cubic
end CentralSimpleAlgebrasAndCubics
