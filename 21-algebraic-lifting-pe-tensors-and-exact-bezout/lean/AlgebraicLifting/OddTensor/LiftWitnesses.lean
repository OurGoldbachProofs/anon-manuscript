import AlgebraicLifting.OddTensor.LiftBasics

/-! # Nonconstant lifts invisible to alternating backgrounds -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

theorem alternating_diag (hp : 3 ≤ p) {A : Square n (ZMod p)}
    (h : Alternating A) (i : Fin n) : A i i = 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (p := p)
      Nat.prime_two (by omega)
  apply (mul_eq_zero.mp (show 2 * A i i = 0 from ?_)).resolve_left h₂
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp (h i i)

def oddSample (p : ℕ) : Square 3 (ZMod p) := !![1, 0, 0; 0, 1, 1; 0, -1, 0]

def oddLift (p : ℕ) [Fact p.Prime] : Square 3 (ZMod p)[X] :=
  !![X ^ p, X ^ p - X, 0; -(X ^ p - X), X ^ p, X ^ p; 0, -(X ^ p), 0]

theorem odd_lift_formula (hp : 3 ≤ p) (A : Square 3 (ZMod p)) (h : Alternating A) :
    (A.map C + oddLift p).det =
      X ^ p * ((C (A 1 2) + X ^ p) ^ 2 + C (A 0 2) ^ 2) := by
  rw [det_fin_three]
  simp [oddLift, alternating_diag hp h, h 0 1, h 0 2, h 1 2]
  ring

theorem odd_witness (hp : 3 ≤ p) :
    (oddSample p).det = 1 ∧ Interpolates (oddLift p) (oddSample p) ∧
    ¬ Stationary (oddLift p) ∧ Universal Alternating (oddLift p) := by
  refine ⟨by simp [oddSample, det_fin_three], ?_, ?_, ?_⟩
  · intro i j
    rw [← vanishing_iff_dvd]
    intro a
    fin_cases i <;> fin_cases j <;> simp [oddLift, oddSample, ZMod.pow_card]
  · intro h
    simpa [oddLift, derivative_pow] using h 0 1
  · intro A h
    rw [odd_lift_formula hp A h]
    simp [derivative_pow]

def evenLift (p : ℕ) [Fact p.Prime] : Square 2 (ZMod p)[X] :=
  (X ^ p : (ZMod p)[X]) • !![1, X ^ p - X; X ^ p - X, 1 + (X ^ p - X) ^ 2]

theorem even_lift_formula (hp : 3 ≤ p) (A : Square 2 (ZMod p)) (h : Alternating A) :
    (A.map C + evenLift p).det = (X ^ p) ^ 2 + C (A 0 1) ^ 2 := by
  rw [det_fin_two]
  simp [evenLift, alternating_diag hp h, h 0 1]
  ring

theorem even_witness (hp : 3 ≤ p) :
    Interpolates (evenLift p) 1 ∧ (evenLift p).map (eval 1) = 1 ∧
    ¬ Stationary (evenLift p) ∧ Universal Alternating (evenLift p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← vanishing_iff_dvd]
    intro a
    fin_cases i <;> fin_cases j <;> simp [evenLift, ZMod.pow_card]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evenLift]
  · intro h
    simpa [evenLift, derivative_pow, X_ne_zero] using h 0 1
  · intro A h
    rw [even_lift_formula hp A h]
    simp [derivative_pow]

end AlgebraicLifting.OddTensor.Lift
