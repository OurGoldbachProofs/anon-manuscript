import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- The tangent construction on the diagonal cubic is integral in these coordinates. -/
theorem cubicStep (x y z : ℤ) (h : x^3-y^3=9*z^3) :
    (x*(x^3-2*y^3))^3-(y*(y^3-2*x^3))^3 = 9*(z*(x^3+y^3))^3 := by
  linear_combination (x^3+y^3)^3 * h

theorem threeCannotDivide (X Y w : ℤ) (h : X-Y=9*w) (c : IsCoprime X Y) :
    IsCoprime Y 3 ∧ ¬ 3 ∣ Y := by
  have e : X = Y + 3*(3*w) := by linear_combination h
  have cp : IsCoprime Y (3*(3*w)) := by
    have aux := c.symm
    rw [e] at aux
    exact IsCoprime.of_mul_add_left_right (by simpa using aux : IsCoprime Y (Y*1+3*(3*w)))
  refine ⟨cp.of_mul_right_left, ?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨a,b,eq⟩ := cp.of_mul_right_left
  have impossible : (3 : ℤ) ∣ 1 := ⟨a*d+b, by linear_combination -eq + a*hd⟩
  exact (by decide : ¬(3:ℤ) ∣ 1) impossible

theorem cubicCoprime (x y z : ℤ) (h : x^3-y^3=9*z^3) (c : IsCoprime x y) :
    IsCoprime (x*(x^3-2*y^3)) (y*(y^3-2*x^3)) := by
  have c₃ : IsCoprime (x^3) (y^3) := c.pow
  have hy := (threeCannotDivide _ _ _ h c₃).1
  have ha : IsCoprime (x^3-2*y^3) (3:ℤ) := by
    rw [show x^3-2*y^3 = -(y^3)+(3*z^3)*3 by linear_combination h]
    exact IsCoprime.add_mul_right_left_iff.mpr hy.neg_left
  have hb : IsCoprime (x^3-2*y^3) (y^3) := IsCoprime.sub_mul_right_left_iff.mpr c₃
  have hc : IsCoprime (x^3-2*y^3) (y^3-2*x^3) := by
    apply (IsCoprime.add_mul_right_right_iff (z:=(2:ℤ))).mp
    rw [show y^3-2*x^3+2*(x^3-2*y^3) = -(3*y^3) by ring]
    exact (ha.mul_right hb).neg_right
  have hx : IsCoprime (x^3) (y^3-2*x^3) := IsCoprime.sub_mul_right_right_iff.mpr c₃
  exact (c.mul_right ((IsCoprime.pow_left_iff (by decide : 0 < 3)).mp hx)).mul_left
    (((IsCoprime.pow_right_iff (by decide : 0 < 3)).mp hb).mul_right hc)

theorem cubicArbitraryDepth (n : ℕ) :
    ∃ x y z : ℤ, x^3-y^3=9*z^3 ∧ IsCoprime x y ∧ 919 ∣ x ∧ 271 ∣ y ∧
      2^(n+1) ∣ z ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  induction n with
  | zero =>
    exact ⟨919,271,438,by decide,⟨248,-841,by decide⟩,dvd_refl _,dvd_refl _,
      by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨x,y,z,h,c,dx,dy,dz,nx,ny,nz⟩ := ih
    have nd := (threeCannotDivide (x^3) (y^3) _ h c.pow).2
    have ha : x^3-2*y^3 ≠ 0 := by omega
    have hb : y^3-2*x^3 ≠ 0 := by omega
    have hs : x^3+y^3 ≠ 0 := by omega
    have even : 2 ∣ z := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) dz
    have he : (2:ℤ) ∣ z^3 := dvd_trans even (dvd_pow_self _ (by decide : 3 ≠ 0))
    have sum : 2 ∣ x^3+y^3 := by omega
    refine ⟨_,_,_,cubicStep x y z h,cubicCoprime x y z h c,dx.mul_right _,dy.mul_right _,
      ?_,mul_ne_zero nx ha,mul_ne_zero ny hb,mul_ne_zero nz hs⟩
    rw [pow_succ]
    exact mul_dvd_mul dz sum

theorem fixedNineUnbounded (n : ℕ) :
    ∃ x y z : ℤ, y^3+9*z^3=x^3 ∧ IsCoprime x y ∧
      919 ≤ x.natAbs ∧ 271 ≤ y.natAbs ∧ 2^(n+1) ≤ z.natAbs := by
  obtain ⟨x,y,z,h,c,dx,dy,dz,nx,ny,nz⟩ := cubicArbitraryDepth n
  refine ⟨x,y,z,by omega,c,Int.natAbs_le_of_dvd_ne_zero dx nx,
    Int.natAbs_le_of_dvd_ne_zero dy ny,?_⟩
  simpa using Int.natAbs_le_of_dvd_ne_zero dz nz

#print axioms cubicStep
#print axioms threeCannotDivide
#print axioms cubicCoprime
#print axioms cubicArbitraryDepth
#print axioms fixedNineUnbounded

end GeneralizedFermatOrderThree
