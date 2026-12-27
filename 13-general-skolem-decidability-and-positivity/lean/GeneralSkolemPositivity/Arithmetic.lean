import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

/-- The factor two is needed at most once, since the other coprime factor is odd. -/
theorem totient_pair (q : ℕ) :
    q ≤ 2 * q.totient ^ 2 ∧ (¬ 2 ∣ q → q ≤ q.totient ^ 2) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow_succ hp, mul_pow, pow_succ p n]
      have hpow : p ^ n ≤ (p ^ n) ^ 2 :=
        Nat.le_self_pow (by decide) _
      by_cases h : p = 2
      · subst p
        simp only [show 2 - 1 = (1 : ℕ) by decide, one_pow, mul_one]
        constructor
        · rw [mul_comm]
          exact Nat.mul_le_mul_left 2 hpow
        · exact fun hodd => False.elim (hodd (dvd_mul_left 2 _))
      · have hp2 := hp.two_le
        have h3 : 3 ≤ p := by omega
        have hsq : p ≤ (p - 1) ^ 2 := by
          have he : p = p - 1 + 1 := by omega
          nlinarith only [he, show 2 ≤ p - 1 by omega]
        have hn := Nat.mul_le_mul hpow hsq
        exact ⟨by omega, fun _ => hn⟩
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · by_cases h : 2 ∣ a
      · have h' : ¬ 2 ∣ b := by
          intro hb'
          have := Nat.dvd_gcd h hb'
          rw [hab.gcd_eq_one] at this
          contradiction
        rw [← mul_assoc]
        exact Nat.mul_le_mul ha.1 (hb.2 h')
      · rw [mul_left_comm]
        exact Nat.mul_le_mul (ha.2 h) hb.1
    · intro h
      exact Nat.mul_le_mul (ha.2 fun d => h (dvd_mul_of_dvd_left d b))
        (hb.2 fun d => h (dvd_mul_of_dvd_right d a))

theorem torsion_order {D q : ℕ} (h : q.totient ≤ D) : q ≤ 2 * D ^ 2 :=
  (totient_pair q).1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))

theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have ht := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' (by norm_num), Real.log_sqrt hx.le] at h
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

def nodeLimit (δ L₁ L₀ : ℚ) : ℕ :=
  ⌈(1 + (L₁ + L₀ + 2 * δ) / δ) ^ 2⌉₊

theorem stop_real {x δ a b : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : δ * x ≤ a * Real.log (x + 2) + b) :
    x < (1 + (a + b + 2 * δ) / δ) ^ 2 := by
  let t := Real.sqrt (x + 2)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have ht2 : t ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have hlog : a * Real.log (x + 2) ≤ a * t :=
    mul_le_mul_of_nonneg_left (log_sqrt_bound (by linarith)) ha
  have hmul : (b + 2 * δ) * 1 ≤ (b + 2 * δ) * t :=
    mul_le_mul_of_nonneg_left ht (by linarith)
  have ht' : t ≤ (a + b + 2 * δ) / δ := by
    apply (le_div_iff₀ hd).mpr
    apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
    nlinarith only [congrArg (δ * ·) ht2, hmul, hlog, h]
  nlinarith only [ht, ht2, ht', sq_nonneg ((a + b + 2 * δ) / δ - t)]

theorem stop_node {n : ℕ} {δ a b : ℚ} (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (δ : ℝ) * n ≤ a * Real.log (n + 2) + b) : n < nodeLimit δ a b := by
  apply Nat.lt_ceil.mpr
  have hh := stop_real (Nat.cast_nonneg n) (by exact_mod_cast hd : 0 < (δ : ℝ))
    (by exact_mod_cast ha : 0 ≤ (a : ℝ)) (by exact_mod_cast hb : 0 ≤ (b : ℝ)) h
  exact_mod_cast hh

#print axioms totient_pair
#print axioms torsion_order
#print axioms log_sqrt_bound
#print axioms stop_real
#print axioms stop_node

end GeneralSkolemPositivity
