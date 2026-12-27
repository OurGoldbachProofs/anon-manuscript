import K3HassePrincipleAndAllOrderFibrations.KhfHilbertNorm
import K3HassePrincipleAndAllOrderFibrations.KhfPlaneLocal
import K3HassePrincipleAndAllOrderFibrations.KhfBaseT
import K3HassePrincipleAndAllOrderFibrations.KhfBaseV

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
open Hilbert
variable {p : ℕ} [Fact p.Prime] {a b c d e f w : ℤ}

theorem transfer (hp : p ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : b*c=d^2-a*e^2) :
    symbol p (ofZ a ha) (ofZ b hb) = symbol p (ofZ a ha) (ofZ c hc) := by
  have t := normSymbol hp ha (mul_ne_zero hb hc) h
  have eq : ofZ (b*c) (mul_ne_zero hb hc) = ofZ b hb * ofZ c hc := by
    apply Units.ext
    simp [ofZ]
  rw [eq,symbol_mul_right] at t
  rcases symbol_sign p (ofZ a ha) (ofZ b hb) with x|x <;>
    rcases symbol_sign p (ofZ a ha) (ofZ c hc) with y|y <;> simp [x,y] at t ⊢

theorem minorUnit (hp : p ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b=d^2-a*c) (u : (b:ZMod p) ≠ 0) :
    symbol p (ofZ a ha) (ofZ b hb) = 1 := by
  obtain ⟨o,t⟩ := unitOrder u hb
  rw [odd_formula hp,o,t,mul_zero,mul_zero,pow_zero,pow_zero,one_mul,one_mul]
  by_cases v : (a:ZMod p) = 0
  · have sqr : IsSquare (b:ZMod p) := ⟨d, by rw [h]; push_cast; rw [v]; ring⟩
    rw [(legendreSym.eq_one_iff p u).mpr sqr,one_pow]
  rw [(unitOrder v ha).1,pow_zero]

theorem residual {K : Type*} [Field K] {a b c d e f w : K}
    (h : w^2=disc a b c d e f) (na : a ≠ 0)
    (u : d^2-a*b=0) (v : e^2-a*c=0) (ns : ¬IsSquare a) : Small a b c d e f := by
  have j := jacobi h
  rw [u,zero_mul,eq_comm,sub_eq_zero] at j
  have zw : w=0 := by
    by_contra nw
    exact ns ⟨(a*f-d*e)/w,by rw [← sq,div_pow,j,mul_div_cancel_right₀ _ (pow_ne_zero 2 nw)]⟩
  have l : a*f-d*e=0 := by simpa [zw] using j
  refine ⟨u,v,?_,l,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 na)
    linear_combination (a*f+d*e)*l + e^2*u + a*b*v
  · apply mul_left_cancel₀ na
    linear_combination -e*u-d*l
  · apply mul_left_cancel₀ na
    linear_combination -d*v-e*l

theorem failure (hp : p ≠ 2) (ha : a ≠ 0) (hd : d^2-a*b ≠ 0)
    (eq : w^2=disc a b c d e f)
    (rank : Small (a:ZMod p) b c d e f → IsSquare (a:ZMod p))
    (bad : symbol p (ofZ a ha) (ofZ (d^2-a*b) hd) ≠ 1) :
    (a:ZMod p)=0 ∧ (d:ZMod p)=0 ∧ (e:ZMod p)=0 := by
  have u : ((d^2-a*b:ℤ):ZMod p)=0 := by
    by_contra hu
    exact bad (minorUnit hp ha hd rfl hu)
  have v : ((e^2-a*c:ℤ):ZMod p)=0 := by
    by_contra hv
    have nz : e^2-a*c ≠ 0 := fun h => hv (by rw [h,Int.cast_zero])
    exact bad ((transfer hp ha hd nz (jacobi eq)).trans (minorUnit hp ha nz rfl hv))
  push_cast at u v
  have az : (a:ZMod p)=0 := by
    by_contra hn
    have h : (w:ZMod p)^2=disc (a:ZMod p) b c d e f := by
      simpa [disc] using congrArg (Int.castRingHom (ZMod p)) eq
    have sqr : IsSquare (a:ZMod p) := by
      by_contra ns
      exact ns (rank (residual h hn u v ns))
    obtain ⟨o,t⟩ := unitOrder hn ha
    apply bad
    rw [odd_formula hp,o,t,(legendreSym.eq_one_iff p hn).mpr sqr]
    simp
  exact ⟨az,by simpa [az] using u,by simpa [az] using v⟩

theorem oddChart (hp : p ≠ 2) {x y z : ℤ} (b : Base (x:ZMod p) y z)
    (eq : w^2=form x y z) (ha : qa x y z ≠ 0) (hb : qb x y z ≠ 0) (hd : ab x y z ≠ 0) :
    symbol p (ofZ (qa x y z) ha) (ofZ (ab x y z) hd) = 1 := by
  rw [determinant] at eq
  simp only [minor_ab] at hd ⊢
  by_contra bad
  have hA : Small (↑(qa x y z):ZMod p) ↑(qb x y z) ↑(qc x y z) ↑(qd x y z) ↑(qe x y z)
      ↑(qf x y z) → IsSquare (↑(qa x y z):ZMod p) := by
    simp only [qa,qb,qc,qd,qe,qf,Int.cast_pow,Int.cast_neg,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_one]
    exact fun h => ⟨_,(rankDrop b h).trans (sq _ )⟩
  obtain ⟨u,r,s⟩ := failure hp ha hd eq hA bad
  have hb' : (qd x y z)^2-qb x y z*qa x y z ≠ 0 := by rwa [mul_comm (qb x y z)]
  have bad' : symbol p (ofZ (qb x y z) hb) (ofZ _ hb') ≠ 1 := by
    have hx : qa x y z * qb x y z = qd x y z ^ 2 - (qd x y z ^ 2-qa x y z*qb x y z)*1^2 := by ring
    have h := transfer hp hd ha hb hx
    rw [symbol_comm, symbol_comm p (ofZ _ hd)] at h
    simp only [mul_comm (qb x y z) (qa x y z)] at hb' ⊢
    exact h ▸ bad
  have eq' : w^2=disc (qb x y z) (qa x y z) (qc x y z) (qd x y z) (qf x y z) (qe x y z) := by
    rw [eq,disc,disc]; ring
  obtain ⟨v,_,t⟩ := failure hp hb hb' eq' (by
    simp only [qa,qb,qc,qd,qe,qf,Int.cast_pow,Int.cast_neg,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_one]
    rintro ⟨i,j,k,l,m,n⟩
    refine ⟨_,(rankDropB b ⟨?_,k,j,m,l,?_⟩).trans (sq _)⟩
    · rw [mul_comm (qa _ _ _)]; exact i
    · rw [mul_comm (qe _ _ _)]; exact n) bad'
  have ux := certVx (x:ZMod p) y z
  have uy := certVy (x:ZMod p) y z
  have uz := certVz (x:ZMod p) y z
  have h2 : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 hp
  simp only [qa,qb,qd,qe,qf,Int.cast_pow,Int.cast_neg,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_one] at u r s v t
  simp only [qa,qb,qd,qe,qf,u,r,s,v,t,mul_zero,add_zero,mul_eq_zero,h2,false_or,
    pow_eq_zero_iff (by decide : 4 ≠ 0)] at ux uy uz
  exact b ⟨ux,uy,uz⟩
end Sextic

end K3HassePrincipleAndAllOrderFibrations
