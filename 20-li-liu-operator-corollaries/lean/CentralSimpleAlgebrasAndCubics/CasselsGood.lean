import CentralSimpleAlgebrasAndCubics.CubicCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Eisen Cyclic
variable {p : ℕ} [Fact p.Prime]

lemma local_cyclotomic {w : ℤ_[p]} (hw : IsPrimitiveRoot w 3) : w^2+w+1=0 := by
  apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
    linear_combination hw.pow_eq_one)).resolve_left
  exact sub_ne_zero.mpr (hw.ne_one (by decide))

def Harmless (a : ℤ_[p]) (f g : ℤ_[p] → ℤ_[p]) : Prop :=
  (∃ c : ℚ_[p], c^3=a) ∨
  ((∃ w : ℤ_[p], IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot (PadicInt.toZMod w) 3) ∧
    ∀ w : ℤ_[p], IsPrimitiveRoot w 3 → IsPrimitiveRoot (PadicInt.toZMod w) 3 →
      Patch (a:ℚ_[p]) w (f w) (g w))

lemma harmless_of_regular {a : ℤ_[p]} {f g : ℤ_[p] → ℤ_[p]} (hp : p ≠ 3)
    (ha : PadicInt.toZMod a ≠ 0)
    (h : ∀ w : ℤ_[p], IsPrimitiveRoot w 3 → IsPrimitiveRoot (PadicInt.toZMod w) 3 →
      (¬∃ c : ZMod p, c^3=PadicInt.toZMod a) →
      (PadicInt.toZMod (f w) ≠ 0 ∨ PadicInt.toZMod (g w) ≠ 0) ∧
      ∃ u v t : ℚ_[p], (f w:ℚ_[p])*g w = u^3+(a:ℚ_[p])*v^3+(a:ℚ_[p])^2*t^3-
        3*(a:ℚ_[p])*u*v*t) : Harmless a f g := by
  by_cases hc : ∃ c : ZMod p, c^3 = PadicInt.toZMod a
  · obtain ⟨c,hc⟩ := hc
    exact .inl (lift_cube hp ha hc)
  by_cases hi : p%3=2
  · exact .inl (inert_cube hi ha)
  have h0 : ¬3 ∣ p := fun e => hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (Fact.out : p.Prime)).mp e).symm
  refine .inr ⟨roots_over_split (by omega),fun w hw hr => ?_⟩
  obtain ⟨hu,u,v,t,e⟩ := h w hw hr hc
  exact patch_units hp hr hw ha hu e

noncomputable def cgFirst (P : LocalPoint p 5 9 10 12) (w : ℤ_[p]) :=
  -9 * planeH w P.x (w^2*P.y) (w*P.z)

noncomputable def cgSecond (P : LocalPoint p 5 9 10 12) (w : ℤ_[p]) :=
  -12 * planeH (-(1+w)) P.x (w^2*P.y) (w*P.z)

theorem cassels_good (hp : p ≠ 3) (hp' : p ≠ 2) (P : LocalPoint p 5 9 10 12) :
    Harmless 18 (cgFirst P) (cgSecond P) := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_two hp'
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three hp
  apply harmless_of_regular hp
  · rw [map_ofNat,show (18:ZMod p)=2*3^2 by ring]
    exact mul_ne_zero h2 (pow_ne_zero _ h3)
  intro w hw hr hc
  rw [map_ofNat] at hc
  have h5 : p ≠ 5 := by
    intro e
    subst p
    have h5 : (5:ZMod 5)=0 := by simpa using ZMod.natCast_self 5
    exact hc ⟨2,by linear_combination -2*h5⟩
  have : NeZero (2:ZMod p) := ⟨h2⟩
  have : NeZero (3:ZMod p) := ⟨h3⟩
  have : NeZero (5:ZMod p) := ⟨by simpa using prime_unit Nat.prime_five h5⟩
  have hrot : 5*P.x^3+9*(w^2*P.y)^3+10*(w*P.z)^3+12*P.t^3=0 := by
    rw [mul_pow,mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,hw.pow_eq_one,
      one_pow,one_mul,one_mul]
    simpa using P.equation
  constructor
  · have hprim : ¬(PadicInt.toZMod P.x = 0 ∧ PadicInt.toZMod (w^2*P.y) = 0 ∧
        PadicInt.toZMod (w*P.z) = 0 ∧ PadicInt.toZMod P.t = 0) := by
      simpa [hr.ne_zero (by decide)] using local_primitive P
    have he := congrArg PadicInt.toZMod hrot
    simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at he
    simp only [map_mul,map_pow] at hprim
    have hz := chart_regular (cyclotomic_eq hr) he hprim hc
    have h9 : (9:ZMod p) ≠ 0 := by rw [show (9:ZMod p)=3^2 by ring]; exact pow_ne_zero _ h3
    have h12 : (12:ZMod p) ≠ 0 := by
      rw [show (12:ZMod p)=2^2*3 by ring]; exact mul_ne_zero (pow_ne_zero _ h2) h3
    simp only [cgFirst,cgSecond,planeH,planeU,planeV,map_neg,map_one,map_add,map_sub,
      map_pow,map_mul,map_ofNat,ne_eq,mul_eq_zero,neg_eq_zero,h9,h12,false_or]
    exact or_iff_not_imp_left.mpr (fun h => hz (not_not.mp h))
  · let A := 6*planeA P.x (w^2*P.y) (w*P.z)
    let B := 6*((P.x-3*(w^2*P.y))*P.t)
    have he : cgFirst P w * cgSecond P w = A^3+18*B^3 := by
      unfold cgFirst cgSecond A B
      linear_combination 108 * plane_identity _ _ _ _ _ (local_cyclotomic hw) hrot
    refine ⟨A,B,0,?_⟩
    rw [zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero,mul_zero,sub_zero]
    have e := congrArg PadicInt.Coe.ringHom he
    simp only [map_mul,map_add,map_pow] at e
    exact e

end Cubic
end CentralSimpleAlgebrasAndCubics
