import CentralSimpleAlgebrasAndCubics.CyclicTransition
import CentralSimpleAlgebrasAndCubics.CubicLocalHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic
open CentralSimpleAlgebrasAndCubics.Cubic
variable {p : ℕ} [Fact p.Prime]

lemma finite_norm {r d : ZMod p} (hr : IsPrimitiveRoot r 3) (hd : ∀ s : ZMod p, s^3 ≠ d)
    (b : ZMod p) : ∃ u v t : ZMod p, u^3+d*v^3+d^2*t^3-3*d*u*v*t=b := by
  let := Fact.mk (cubic_field hd)
  let := cubic_finite d
  let := Module.finite_of_finite (ZMod p) (M := Kummer d)
  obtain ⟨z,hz⟩ := FiniteField.norm_surjective (ZMod p) (Kummer d) b
  obtain ⟨u,v,t,rfl⟩ := triple_surjective z
  exact ⟨u,v,t,(norm_triple hd hr u v t).symm.trans hz⟩

lemma lift_cube {a : ℤ_[p]} (hp : p ≠ 3) (ha : PadicInt.toZMod a ≠ 0)
    {s : ZMod p} (hs : s^3 = PadicInt.toZMod a) : ∃ z : ℚ_[p], z^3 = a := by
  let v : ℤ_[p] := s.val
  have hv : PadicInt.toZMod (v^3) = PadicInt.toZMod a := by simp [v,hs]
  obtain ⟨w,hw⟩ := smooth_lift (a := v^3) (b := -a) hp (hv.trans_ne ha)
    (by rw [map_add,hv,map_neg,add_neg_cancel])
  exact ⟨↑(v*w),by rw [← PadicInt.coe_pow,mul_pow,sub_eq_zero.mp (by simpa [sub_eq_add_neg] using
    (show v^3*w^3 + -a = 0 from hw) : v^3*w^3 - a = 0)]⟩

lemma inert_cube {a : ℤ_[p]} (hp : p%3 = 2) (ha : PadicInt.toZMod a ≠ 0) :
    ∃ z : ℚ_[p], z^3 = a := by
  apply lift_cube (by omega) ha (s := PadicInt.toZMod a ^ ((2*p-1)/3))
  rw [← pow_mul,show (2*p-1)/3 * 3 = (p-1)*2+1 by omega,pow_succ,pow_mul,
    ZMod.pow_card_sub_one_eq_one ha,one_pow,one_mul]

theorem unit_norm {r : ZMod p} {a b : ℤ_[p]} (hp : p ≠ 3) (hr : IsPrimitiveRoot r 3)
    (ha : ∀ s : ZMod p, s^3 ≠ PadicInt.toZMod a) (hb : PadicInt.toZMod b ≠ 0) :
    ∃ u v t : ℚ_[p], u^3+(a:ℚ_[p])*v^3+(a:ℚ_[p])^2*t^3-3*(a:ℚ_[p])*u*v*t=b := by
  obtain ⟨u,v,t,h⟩ := finite_norm hr ha (PadicInt.toZMod b)
  let U : ℤ_[p] := u.val
  let V : ℤ_[p] := v.val
  let T : ℤ_[p] := t.val
  let N := U^3+a*V^3+a^2*T^3-3*a*U*V*T
  have he : PadicInt.toZMod N = PadicInt.toZMod b := by simpa [N,U,V,T,map_ofNat] using h
  obtain ⟨s,hs⟩ := smooth_lift (a := N) (b := -b) hp (he.trans_ne hb)
    (by rw [map_add,he,map_neg,add_neg_cancel])
  have h' : (U*s)^3+a*(V*s)^3+a^2*(T*s)^3-3*a*(U*s)*(V*s)*(T*s)=b := by
    unfold N at hs
    linear_combination hs
  refine ⟨↑(U*s),↑(V*s),↑(T*s),?_⟩
  have e := congrArg PadicInt.Coe.ringHom h'
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at e
  simp only [PadicInt.coe_mul]
  exact e

theorem unit_split {r : ZMod p} {a b : ℤ_[p]} {ω : ℚ_[p]} (hp : p ≠ 3)
    (hr : IsPrimitiveRoot r 3) (hw : IsPrimitiveRoot ω 3)
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0) :
    Nonempty (Symbol (a:ℚ_[p]) b ω ≃ₐ[ℚ_[p]] Mat ℚ_[p]) := by
  have ha' : (a:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun e => ha (by rw [e,map_zero]))
  have hb' : (b:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun e => hb (by rw [e,map_zero]))
  by_cases h : ∃ s : ℚ_[p], s^3 = (a:ℚ_[p])
  · obtain ⟨s,hs⟩ := h
    exact ⟨split_left ha' hb' hw hs⟩
  have hn : ∀ s : ZMod p, s^3 ≠ PadicInt.toZMod a := fun _ e => h (lift_cube hp ha e)
  push Not at h
  exact (split_iff_cubic h hb' hw).mpr (unit_norm hp hr hn hb)

end Cyclic
end CentralSimpleAlgebrasAndCubics
