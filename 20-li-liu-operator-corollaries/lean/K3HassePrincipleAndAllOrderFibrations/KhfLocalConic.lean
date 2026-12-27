import K3HassePrincipleAndAllOrderFibrations.KhfOddCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
variable {R : Type*} [CommRing R] [IsDomain R] {a b c d u v : R}

def Iso (a b : R) := ∃ x y z : R, x^2=a*y^2+b*z^2 ∧ (y ≠ 0 ∨ z ≠ 0)

omit [IsDomain R] in
theorem Iso.symm (h : Iso a b) : Iso b a := by
  obtain ⟨x,y,z,e,n⟩ := h
  exact ⟨x,z,y,by rw [e,add_comm],n.symm⟩

theorem squareIso (h : IsSquare a) : Iso a b := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x,1,0,by ring,.inl one_ne_zero⟩

theorem Iso.transfer (nc : c ≠ 0) (q : b*c=u^2-a*v^2) (h : Iso a c) : Iso a b := by
  obtain ⟨x,y,z,e,n⟩ := h
  by_cases nz : z=0
  · subst z; exact ⟨x,y,0,by simpa using e,n⟩
  exact ⟨u*x+a*v*y,u*y+v*x,c*z,by
    linear_combination (u^2-a*v^2)*e - c*z^2*q,.inr (mul_ne_zero nc nz)⟩

theorem turnIso (hb : b ≠ 0) (h : Iso b (d^2-a*b)) : Iso a (d^2-a*b) :=
  (Iso.transfer hb (u:=d) (v:=1) (by ring) h.symm).symm

theorem minIso (nc : c ≠ 0) (h : IsSquare c) : Iso a (u^2-a*c) :=
  turnIso nc (squareIso h)

variable {p : ℕ} [Fact p.Prime]
open PadicInt Polynomial

theorem liftIso (hp : p ≠ 2) {a b : ℤ_[p]} (h : toZMod a ≠ 0)
    (s : IsSquare (toZMod a)) : Iso a b := by
  obtain ⟨v,e⟩ := Surface.root_unit hp h s
  exact squareIso ⟨v,by rw [← sq,e]⟩

theorem unitsIso (hp : p ≠ 2) {a b : ℤ_[p]} (ha : toZMod a ≠ 0) (hb : toZMod b ≠ 0) :
    Iso a b := by
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow_sub_C two_pos (toZMod b)) (degree_C_mul_X_pow 2 (neg_ne_zero.mpr ha))
    (by rw [ZMod.card]; obtain ⟨k,e⟩ := Nat.Prime.odd_of_ne_two Fact.out hp; omega)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_mul] at h
  by_cases nx : x=0
  · rw [nx] at h
    have nn : toZMod (-a*b) ≠ 0 := by rw [map_mul,map_neg]; exact mul_ne_zero (neg_ne_zero.mpr ha) hb
    have sqr : IsSquare (toZMod (-a*b)) := by
      refine ⟨toZMod a*y,?_⟩
      rw [map_mul,map_neg]
      linear_combination toZMod a*h
    obtain ⟨r,t⟩ := Surface.root_unit hp nn sqr
    have nb : b ≠ 0 := fun v => hb (by rw [v,map_zero])
    exact ⟨0,b,r,by rw [t]; ring,.inl nb⟩
  have he : toZMod (a*(y.val:ℤ_[p])^2+b) = x^2 := by
    simp only [map_add,map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val]
    linear_combination -h
  obtain ⟨r,t⟩ := Surface.root_unit hp (by rw [he]; exact pow_ne_zero 2 nx)
    (by rw [he]; exact ⟨x,sq _⟩)
  exact ⟨r,y.val,1,by rw [t];ring,.inr one_ne_zero⟩

theorem minorIso (hp : p ≠ 2) {a b d : ℤ_[p]} (h : toZMod (d^2-a*b) ≠ 0) :
    Iso a (d^2-a*b) := by
  by_cases n : toZMod a = 0
  · exact (liftIso hp h ⟨toZMod d,by rw [map_sub,map_pow,map_mul,n]; ring⟩).symm
  exact unitsIso hp n h

end Sextic

end K3HassePrincipleAndAllOrderFibrations
