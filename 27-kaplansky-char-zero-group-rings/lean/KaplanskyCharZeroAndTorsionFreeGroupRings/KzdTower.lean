import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdJet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {R S : Type*} [Ring R] [Ring S]

def rightLift (a b : R) (n : ℕ) : R :=
  Nat.rec 0 (fun _ z => b + z*(1-a*b)) n

def kernelLift (a b c : R) (n : ℕ) := (1-rightLift a b n*a)*c

theorem liftEquation (a b : R) (n : ℕ) :
    a * rightLift a b n = 1 - (1-a*b)^n := by
  induction n with
  | zero => simp [rightLift]
  | succ n ih =>
    change a * (b + rightLift a b n * (1-a*b)) = _
    rw [mul_add, ← mul_assoc, ih, pow_succ, sub_mul, one_mul]; abel

theorem liftedProduct (a b c : R) (n : ℕ) :
    a * kernelLift a b c n = (1-a*b)^n * (a*c) := by
  rw [kernelLift, ← mul_assoc, mul_sub, mul_one, ← mul_assoc, liftEquation, sub_mul (1 : R) _ a,
    one_mul, sub_sub_cancel, mul_assoc]

theorem liftedResidue (f : R →+* S) {a b c : R} (h : f a * f c = 0) (n : ℕ) :
    f (kernelLift a b c n) = f c := by
  rw [kernelLift, map_mul, map_sub, map_one, map_mul, sub_mul, one_mul, mul_assoc,
    h, mul_zero, sub_zero]

theorem liftedNonzero (f : R →+* S) {a b c : R} (h : f a * f c = 0)
    (hc : f c ≠ 0) (n : ℕ) : kernelLift a b c n ≠ 0 := by
  intro he
  exact hc ((liftedResidue (b := b) f h n).symm.trans (by rw [he, map_zero]))

theorem allPowers (a b c w : R) (p n : ℕ) (h : 1-a*b=(p:R)*w) :
    a * kernelLift a b c n = (p:R)^n * (w^n*(a*c)) := by
  rw [liftedProduct, h, (Nat.cast_commute p w).mul_pow, mul_assoc]

theorem tangentSurjective {a b : R} (h : a*b=1) (c : R) :
    Function.Surjective (fun t : R × R => a*t.2 + t.1*c) := by
  intro z
  exact ⟨(0,b*z), by simp [← mul_assoc, h]⟩

theorem defectIdempotent {a b : R} (h : a*b=1) :
    (1-b*a)*(1-b*a) = 1-b*a := by
  rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc b, ← mul_assoc a, h, one_mul,
    sub_self, sub_zero]

theorem noBackInverse {a b c : R} (h : a*c=0) (hc : c ≠ 0) : b*a ≠ 1 := by
  intro q
  exact hc (by rw [← one_mul c, ← q, mul_assoc, h, mul_zero])

end KaplanskyCharZeroAndTorsionFreeGroupRings
