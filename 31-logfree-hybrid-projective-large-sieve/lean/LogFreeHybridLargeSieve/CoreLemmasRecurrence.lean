import LogFreeHybridLargeSieve.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem consecutive (q i : ℕ) : Nat.Coprime (U q i) (U q (i+1)) := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    rw [U, add_comm (q * _), Nat.coprime_add_mul_right_right]
    exact ih.symm

theorem addition (q a b : ℕ) :
    U q (a+b+1) = U q (a+1)*U q (b+1) + U q a*U q b := by
  induction b using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U, mul_comm]
  | more b ih jh =>
    rw [show a+(b+2)+1 = a+(b+1)+1+1 by omega, U.eq_3, jh, ← Nat.add_assoc a b 1, ih,
      U.eq_3 q (b+1), U.eq_3 q b]
    ring

theorem strongGcd (q a b : ℕ) : Nat.gcd (U q a) (U q b) = U q (a.gcd b) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simp [U]
  | H1 a b ha ih =>
    have step (m : ℕ) : Nat.gcd (U q a) (U q (m+a)) = Nat.gcd (U q a) (U q m) := by
      obtain _ | n := a
      · contradiction
      rw [← Nat.add_assoc m n 1, addition, add_comm (_ * _), Nat.gcd_add_mul_right_right,
        (consecutive q n).gcd_mul_right_cancel_right]
    have many (j : ℕ) : Nat.gcd (U q a) (U q (b%a+a*j)) = Nat.gcd (U q a) (U q (b%a)) := by
      induction j with
      | zero => simp
      | succ j h => rw [Nat.mul_succ, ← Nat.add_assoc, step, h]
    have e := many (b/a)
    rw [Nat.mod_add_div] at e
    rw [e, Nat.gcd_comm, ih, ← Nat.gcd_rec]

theorem band (q a b : ℕ) :
    let M := U q (a+1)*U q (b+1)
    M ≤ U q (a+b+1) ∧ q^2 * U q (a+b+1) ≤ (q^2+1)*M := by
  have step (i : ℕ) : q * U q i ≤ U q (i+1) := by
    cases i with
    | zero => simp [U]
    | succ i => rw [U]; omega
  dsimp
  rw [addition]
  constructor
  · omega
  have h := Nat.mul_le_mul (step a) (step b)
  nlinarith

theorem residue (q j : ℕ) :
    (U q (2*j) : ZMod (q^2)) = j*q ∧ (U q (2*j+1) : ZMod (q^2)) = 1 := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    have h : (q : ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow]; simp
    rw [Nat.mul_succ, U.eq_3 q (2*j+1), U.eq_3 q (2*j)]
    push_cast
    rw [ih.1, ih.2]
    constructor
    · ring
    linear_combination ((j : ZMod (q^2))+1)*h

theorem phase (x : ℝ) (hx : |x| ≤ Real.log 2) : 3/4 < Real.cos x := by
  have h := abs_le.mp (hx.trans Real.log_two_lt_d9.le)
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem coherent {n : ℕ} (f : Fin n → ℝ) (h : ∀ i, |f i| ≤ Real.log 2) :
    (3*(n : ℝ)/4)^2 ≤ ‖∑ i, Complex.exp (↑(f i) * Complex.I)‖^2 := by
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (phase _ (h i)).le)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re]
  simp at e
  nlinarith [sq_nonneg (∑ i, Complex.exp (↑(f i) * Complex.I)).im,
    show 0 ≤ (n : ℝ) by positivity]
end LogFreeHybridLargeSieve
