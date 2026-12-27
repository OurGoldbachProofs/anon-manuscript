import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.ProgressionNorms

/-- Affine action on a pair with consecutive product twice a square. -/
def translate (p : ℕ × ℕ) : ℕ × ℕ :=
  (3*p.1+4*p.2+1, 2*p.1+3*p.2+1)

def pair (n : ℕ) : ℕ × ℕ := translate^[n] (1, 1)

theorem pairNext (n : ℕ) : pair (n+1) = translate (pair n) :=
  Function.iterate_succ_apply' translate n _

theorem consecutive (n : ℕ) : (pair n).1 * ((pair n).1+1) = 2*(pair n).2^2 := by
  induction n with
  | zero => norm_num [pair]
  | succ n ih =>
    rw [pairNext]
    simp only [translate]
    nlinarith [ih]

theorem growth : StrictMono (fun n => (pair n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pairNext]
  simp only [translate]
  omega

/-- Both signs of the Pell equation in one growing family. -/
theorem bothNorms (n : ℕ) :
    ∃ a b : ℕ, n < a ∧ a^2 = 2*b^2+1 ∧ (a+2*b)^2+1 = 2*(a+b)^2 := by
  refine ⟨2*(pair (n+1)).1+1, 2*(pair (n+1)).2, ?_, ?_, ?_⟩
  · have h : n+1 ≤ (pair (n+1)).1 := growth.id_le _
    omega
  · nlinarith [consecutive (n+1)]
  · nlinarith [consecutive (n+1)]

theorem squareStep (a t : ℕ) :
    (a+t)^2 = a^2 + t*(2*a+t) := by ring

theorem baseOne (n : ℕ) : (2:ℕ)^2 = 1^(n+2)+3 ∧ (2:ℕ)^3 = 1^(n+2)+7 := by
  simp

theorem singularMordell (t : ℕ) : (t^3)^2 = (t^2)^3 := by ring

theorem scaledMordell (t : ℕ) :
    (2*t^3)^2 = (t^2)^3 + 3*t^6 := by ring

theorem scaledBinary (t : ℕ) :
    (3*(t:ℤ))^3 - 2*(t:ℤ)^3 = 25*(t:ℤ)^3 := by ring

def opposite (n : ℕ) : ℤ := 2*(4^n + (-4)^n)

theorem oppositeRec (n : ℕ) : opposite (n+2) = 16 * opposite n := by
  unfold opposite
  rw [pow_add, pow_add]
  ring

theorem evenSquares (n : ℕ) : opposite (2*n) = (2 * 4^n)^2 := by
  unfold opposite
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, Even.neg_pow (even_two_mul n)]
  ring

theorem oddZeros (n : ℕ) : opposite (2*n+1) = 0 := by
  unfold opposite
  rw [pow_succ, pow_succ, pow_mul, pow_mul]
  norm_num

theorem tripleAP (p q : ℤ) :
    (p^2-2*p*q-q^2)^2 + (p^2+2*p*q-q^2)^2 = 2*(p^2+q^2)^2 := by ring

theorem cubicProgression (t z : ℚ) (h : t^3-t = 6*z^3) :
    (t-1)*t*(t+1) = 6*z^3 := by linear_combination h

theorem fourthProgression (t z : ℚ) (ht : t ≠ 0)
    (h : (3456*z/t^2)^2 = (144/t+88)^3-2496*(144/t+88)+35840) :
    t*(t+1)*(t+2)*(t+3) = 24*z^2 := by
  field_simp at h
  linarith only [h]

end EffectiveHallPillaiAndIntegralCurves.ProgressionNorms

#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.pairNext
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.consecutive
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.growth
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.bothNorms
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.squareStep
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.baseOne
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.singularMordell
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.scaledMordell
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.scaledBinary
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.oppositeRec
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.evenSquares
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.oddZeros
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.tripleAP
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.cubicProgression
#print axioms EffectiveHallPillaiAndIntegralCurves.ProgressionNorms.fourthProgression
