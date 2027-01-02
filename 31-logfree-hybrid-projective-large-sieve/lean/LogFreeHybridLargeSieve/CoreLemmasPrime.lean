import LogFreeHybridLargeSieve.CoreLemmasRecurrence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem cassiniOdd (q j : ℕ) :
    U q (2*j+1)^2 = U q (2*j)*U q (2*j+2)+1 := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [Nat.mul_succ, U.eq_3 q (2*j+2), U.eq_3 q (2*j+1)]
    rw [U.eq_3 q (2*j)] at *
    nlinarith

theorem reflectOdd (q a j : ℕ) :
    U q (a+2*j+1)*U q (2*j+1) = U q (a+2*j+2)*U q (2*j)+U q (a+1) := by
  rw [addition, show a+2*j+2 = a+(2*j+1)+1 by omega, addition]
  have h := congrArg (fun x : ℕ => U q (a+1) * x) (cassiniOdd q j)
  nlinarith

theorem growth (q i : ℕ) (hq : 0 < q) :
    1 ≤ U q (i+1) ∧ U q (i+1) ≤ (q+1)^i ∧ U q i ≤ U q (i+1) := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    rw [U.eq_3, pow_succ]
    have h := Nat.mul_le_mul_left q ih.2.1
    have g := Nat.mul_le_mul_right (U q (i+1)) hq
    simp only [Nat.succ_eq_add_one, zero_add, one_mul] at g
    refine ⟨by omega, ?_, by omega⟩
    nlinarith [ih.2.1, ih.2.2]

theorem powerChoice (q : ℕ) (hq : 5 ≤ q) :
    ∃ j : ℕ, 2^(j+1)*q.size ≤ q^2 ∧ q^2 < 2*2^(j+1)*q.size := by
  have hb := Nat.size_pos.mpr (show 0 < q by omega)
  have hs : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have ht : 2 ≤ q^2/q.size := (Nat.le_div_iff_mul_le hb).mpr (by nlinarith)
  have hu := Nat.lt_log2_self (n := q^2/q.size)
  generalize he : (q^2/q.size).log2 = l at hu
  obtain _ | j := l
  · norm_num at hu
    omega
  refine ⟨j, (Nat.le_div_iff_mul_le hb).mp ?_, ?_⟩
  · rw [← he]
    exact Nat.log2_self_le (by omega)
  rw [pow_succ 2, mul_comm _ 2] at hu
  exact (Nat.div_lt_iff_lt_mul hb).mp hu

theorem digits (q : ℕ) (_hq : 0 < q) : q.size^2 ≤ 4*q := by
  have h (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | k+2 => rw [pow_succ 2]; nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]
  generalize he : q.size = l
  obtain _ | n := l
  · simp
  have e : 2^n ≤ q := Nat.lt_size.mp (by omega)
  exact (h n).trans (by omega)

theorem unbounded (C : ℝ) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧
    C < 9*((q : ℝ)-2)/(256*q.size) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (256*|C|+2)
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (2^m+5)
  have hb := Nat.size_pos.mpr hp.pos
  have he : m < q.size := Nat.lt_size.mpr (by omega)
  have hd : (q.size : ℝ)^2 ≤ 4*q := by exact_mod_cast digits q hp.pos
  have hs : (m : ℝ) < q.size := by exact_mod_cast he
  have h5 : 5 ≤ q := (Nat.le_add_left 5 (2^m)).trans hq
  have ht : (5 : ℝ) ≤ q := by exact_mod_cast h5
  refine ⟨q,hp,h5,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg (α := ℝ) q.size),
    mul_lt_mul_of_pos_right (hm.trans hs) (show (0 : ℝ) < q.size by positivity)]
end LogFreeHybridLargeSieve
