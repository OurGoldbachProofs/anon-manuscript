import LogFreeHybridLargeSieve.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem exponent (k : ℕ) (hk : 2 ≤ k) :
    B k + 1 = 2^(2*k)-4*k ∧ Bp k ≤ B k + 1 := by
  have h : (k-1)^2 + 4*k ≤ 2^(2*k) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.mul_succ 2, pow_add]
      have e : k-1+1 = k := by omega
      rw [Nat.add_sub_cancel]
      nlinarith
  have h1 : 0 < (k-1)^2 := by have : 0 < k-1 := by omega
                              positivity
  unfold B Bp
  omega

theorem threshold (k : ℕ) (hk : 2 ≤ k) (A T L : ℝ)
    (ht : 0 < T) (hl : 1 ≤ L)
    (hs : T ≤ A / L ^ (((B k + 1 : ℕ) : ℝ) / ((k-1 : ℕ) : ℝ))) :
    ∀ j ≤ B k + 1, A*T^(2*k-1)*L^j ≤ (A*T)^k := by
  intro j hj
  have hn : 0 < k-1 := by omega
  have hp : 0 < L := by linarith
  have hd : ((k-1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e := (le_div_iff₀ (by positivity)).mp hs
  have ha : 0 < A := lt_of_lt_of_le (by positivity) e
  have h := pow_le_pow_left₀ (by positivity) e (k-1)
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, div_mul_cancel₀ _ hd, Real.rpow_natCast] at h
  have hv := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hj)
    (show 0 ≤ T^(k-1) by positivity)).trans h
  calc
    _ = A*T^k*(T^(k-1)*L^j) := by rw [show 2*k-1=k+(k-1) by omega, pow_add]; ring
    _ ≤ A*T^k*A^(k-1) := by gcongr
    _ = _ := by rw [mul_pow, mul_right_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem normalize (k : ℕ) (hk : 2 ≤ k) (A T R J : ℝ)
    (ha : 0 < A) (ht : 0 < T) (hr : 0 < R) (hj : 0 < J) :
    A^(2*k)/(R*(A*J/T)) * (A*T)^k / (A*T)^(2*k) = (A/T)^(k-1)/(R*J) := by
  rw [two_mul, pow_add, pow_add, div_pow]
  have e (x : ℝ) : x^k = x^(k-1)*x := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [mul_pow, e A, e T]
  field_simp
end LogFreeHybridLargeSieve
