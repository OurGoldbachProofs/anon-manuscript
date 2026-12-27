import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {R S : Type*} [Ring R] [Ring S]

theorem expandJet (a b x y z c : R) (hu : Commute z a) (hx : Commute z x)
    (h : a*b=z*c) :
    (a+z*x)*(b+z*y) = z*(c + a*y + x*b + z*(x*y)) := by
  rw [add_mul, mul_add, mul_add, h, ← mul_assoc a, hu.symm.eq,
    mul_assoc z x (z*y), ← mul_assoc x z y, hx.symm.eq]
  noncomm_ring

theorem jetCriterion (a b x y c : R) (p : ℕ) (hp : p ≠ 0) [HasUniqueDiv R]
    (h : a*b=(p:R)*c) :
    (∃ d : R, (a+p*x)*(b+p*y)=(p:R)^2*d) ↔
    ∃ w : R, c+a*y+x*b=(p:R)*w := by
  rw [expandJet _ _ _ _ _ _ (Nat.cast_commute p a) (Nat.cast_commute p x) h]
  constructor
  · rintro ⟨d,hd⟩
    rw [pow_two, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul p ((p:R)*d)] at hd
    have e := nsmul_right_injective hp hd
    exact ⟨d-x*y, by rw [mul_sub, ← e, add_sub_cancel_right]⟩
  · rintro ⟨w,hw⟩
    exact ⟨w+x*y, by rw [hw, ← mul_add, ← mul_assoc, pow_two]⟩

theorem jetObstruction (f : R →+* S) (a b x y c : R) (p : ℕ) (hp : p ≠ 0)
    [HasUniqueDiv R] [CharP S p] (h : a*b=(p:R)*c)
    (obs : f c + f a * f y + f x * f b ≠ 0) :
    ¬∃ d : R, (a+p*x)*(b+p*y)=(p:R)^2*d := by
  intro hn
  obtain ⟨w,hw⟩ := (jetCriterion a b x y c p hp h).mp hn
  apply obs
  simpa [CharP.cast_eq_zero S p] using congrArg f hw

theorem jetScalarWall (f : R →+* S) (a b c : R) (p : ℕ) (hp : p ≠ 0)
    [HasUniqueDiv R] [CharP S p] (h : a*b=(p:R)*c)
    (ha : f a = 0) (hb : f b = 0) (hc : f c ≠ 0) (x y : R) :
    ¬∃ d : R, (a+p*x)*(b+p*y)=(p:R)^2*d :=
  jetObstruction f a b x y c p hp h (by simpa [ha,hb] using hc)

end KaplanskyCharZeroAndTorsionFreeGroupRings
