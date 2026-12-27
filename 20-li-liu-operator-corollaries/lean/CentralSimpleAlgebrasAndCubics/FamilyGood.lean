import CentralSimpleAlgebrasAndCubics.CasselsGood

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Eisen Cyclic
variable {K : Type*} [CommRing K]

def firstChart (r M u y z t : K) :=
  M^2*y^3-r*(u*t^3)-(2+r)*(2*M)*y*z*t

def secondChart (r M u y z t : K) :=
  let U := M^2*y^3-r*(u*t^3)
  let W := (2+r)*(2*M)*y*z*t
  U^2+U*W+W^2

lemma norm_charts {r M D u x y z t : K} (hr : r^2+r+1=0)
    (he : x^3 + M^2*y^3 + D*z^3 + u*t^3 = 0) (hv : (2*M)^3 = M^2*u*D) :
    firstChart r M u y z t * secondChart r M u y z t =
      (M^2*y^3-r^2*(u*t^3))^3 + M^2*u*((2+r)*x*y*t)^3 := by
  have dif (Y T : K) : (Y-r*T)^3 - (Y-r^2*T)^3 = -(2+r)^3*Y*T*(Y+T) := by
    have h3 : r^3 = 1 := by linear_combination (r-1)*hr
    have h : (2+r)^3 = 3*(r-r^2) := by linear_combination (r+8)*hr
    calc
      _ = (r^6-r^3)*T^3 + 3*(r^2-r)*Y^2*T + 3*(r^2-r^4)*Y*T^2 := by ring
      _ = _ := by
        rw [show r^6 = 1 by rw [show 6 = 3*2 from rfl,pow_mul,h3,one_pow],
          show r^4 = r by rw [show 4 = 3+1 from rfl,pow_succ,h3,one_mul],h3,h]
        ring
  unfold firstChart secondChart
  dsimp only
  linear_combination dif (M^2*y^3) (u*t^3) -
    (2+r)^3*y^3*z^3*t^3 * hv - (2+r)^3*M^2*u*y^3*t^3 * he

lemma regular_charts {k : Type*} [Field k] {r M D u x y z t : k}
    (hr : IsPrimitiveRoot r 3) (h3 : (3:k) ≠ 0)
    (he : x^3 + M^2*y^3 + D*z^3 + u*t^3 = 0) (hv : (2*M)^3 = M^2*u*D)
    (hd : ¬ ∃ c : k, c^3=D) (hm : M ≠ 0) (hu : u ≠ 0)
    (np : ¬(x=0 ∧ y=0 ∧ z=0 ∧ t=0)) :
    firstChart r M u y z t ≠ 0 ∨ secondChart r M u y z t ≠ 0 := by
  by_contra! h
  have hc := norm_charts (cyclotomic_eq hr) he hv
  rw [h.1,zero_mul] at hc
  have nc := no_cube_partner (mul_ne_zero (pow_ne_zero _ hm) hu) hv hd
  have hz := (cubic_zero nc hc.symm).1
  obtain ⟨hy,ht⟩ := common_zero hr h3 (Y := M^2*y^3) (T := u*t^3)
    (W := (2+r)*(2*M)*y*z*t) h.1 h.2 hz
  have hy' : y=0 := by simpa [hm] using hy
  have ht' : t=0 := by simpa [hu] using ht
  simp [hy',ht'] at he
  obtain ⟨hx,hz'⟩ := cubic_zero hd he
  exact np ⟨hx,hy',hz',ht'⟩

variable {L : List ℕ} {p : ℕ} [Fact p.Prime]

noncomputable def familyFirst (P : FamilyPoint L p) (w : ℤ_[p]) :=
  firstChart w L.prod (fourth L) P.y P.z P.t

noncomputable def familySecond (P : FamilyPoint L p) (w : ℤ_[p]) :=
  secondChart w L.prod (fourth L) P.y P.z P.t

lemma norm_inverse {k : Type*} [Field k] {M D u f g A B : k} (hd : D ≠ 0)
    (hv : (2*M)^3=M^2*u*D) (h : f*g = A^3+M^2*u*B^3) :
    ∃ i j t : k, f*g = i^3+D*j^3+D^2*t^3-3*D*i*j*t := by
  refine ⟨A,0,2*M*B/D,?_⟩
  rw [h,div_pow,mul_pow (2*M),hv]
  field_simp
  ring

theorem family_good (h : Places L) (hk : ¬3 ∣ L.length) (hp : p ≠ 3) (ht : p ≠ 2)
    (hout : p ∉ L) (P : FamilyPoint L p) :
    Harmless (rad L) (familyFirst P) (familySecond P) := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_two ht
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three hp
  have hm : (L.prod : ZMod p) ≠ 0 := fun e =>
    hout (prime_mem Fact.out h ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have hd : PadicInt.toZMod (rad L : ℤ_[p]) ≠ 0 := by
    rw [map_natCast,rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_ne_zero hm (pow_ne_zero _ h2)
  have hu : (fourth L:ZMod p) ≠ 0 := by
    rcases fourth_cases hk with ⟨_,h4⟩|⟨_,h4⟩
    · rw [h4,Int.cast_ofNat,show (4:ZMod p)=2^2 by ring]
      exact pow_ne_zero _ h2
    simpa [h4] using h2
  have he : P.x^3+(L.prod:ℤ_[p])^2*P.y^3+(rad L:ℤ_[p])*P.z^3+(fourth L:ℤ_[p])*P.t^3=0 := by
    simpa only [Int.cast_one,one_mul,Int.cast_pow,Int.cast_natCast] using P.equation
  have hv : (2*(L.prod:ℤ_[p]))^3=(L.prod:ℤ_[p])^2*(fourth L:ℤ_[p])*(rad L:ℤ_[p]) := by
    rcases fourth_cases hk with ⟨h1,h4⟩|⟨h1,h4⟩ <;> norm_num [h1,h4,rad] <;> ring
  apply harmless_of_regular hp hd
  intro r hw hr hc
  constructor
  · have e := congrArg PadicInt.toZMod he
    have v := congrArg PadicInt.toZMod hv
    simp only [map_add,map_pow,map_mul,map_zero,map_natCast,map_intCast,map_ofNat] at e v
    rw [map_natCast] at hc
    have goal := regular_charts hr h3 e v hc hm hu (local_primitive P)
    simpa only [familyFirst,familySecond,firstChart,secondChart,map_pow,map_add,map_sub,
      map_mul,map_ofNat,map_intCast,map_natCast] using goal
  · have h0 : (↑(rad L : ℤ_[p]):ℚ_[p]) ≠ 0 :=
      PadicInt.coe_ne_zero.mpr (fun e => hd (by rw [e,map_zero]))
    have e := congrArg PadicInt.Coe.ringHom (norm_charts (local_cyclotomic hw) he hv)
    have v := congrArg PadicInt.Coe.ringHom hv
    simp only [map_mul,map_pow,map_add,map_ofNat] at e v
    exact norm_inverse h0 v e

end Cubic
end CentralSimpleAlgebrasAndCubics
