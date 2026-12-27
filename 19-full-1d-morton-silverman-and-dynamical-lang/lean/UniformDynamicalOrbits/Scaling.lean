import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.Scaling

/-- Denominator of the transported orbit starting at one. -/
def denom (d n : ℕ) : ℕ := 2 ^ (d ^ n) - 1

def scaled (M : ℕ) (d : ℕ) (x : ℚ) : ℚ := M / ((1 + M / x) ^ d - 1)

theorem denomPos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 0 < denom d n := by
  have h : 1 < 2 ^ (d ^ n) := one_lt_pow₀ (by decide) (by positivity)
  exact Nat.sub_pos_of_lt h

theorem denomStrict {d : ℕ} (hd : 2 ≤ d) : StrictMono (denom d) := by
  intro i j hij
  have h₁ := pow_lt_pow_right₀ (show 1 < d by omega) hij
  have h₂ := pow_lt_pow_right₀ (show 1 < (2 : ℕ) by decide) h₁
  have h₃ : 0 < 2 ^ (d ^ i) := by positivity
  unfold denom
  omega

theorem denomDivides {d i j : ℕ} (hij : i ≤ j) : denom d i ∣ denom d j := by
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow d hij
  unfold denom
  rw [hk, pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2 ^ (d ^ i)) 1 k

theorem castDenom (d n : ℕ) : (denom d n : ℚ) = 2 ^ (d ^ n) - 1 := by
  unfold denom
  rw [Nat.cast_sub (show 1 ≤ 2 ^ (d ^ n) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
  push_cast
  rfl

theorem orbitFormula {M d : ℕ} (hM : 0 < M) (n : ℕ) :
    (scaled M d)^[n] M = (M : ℚ) / denom d n := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hc : (M : ℚ) ≠ 0 := by positivity
    have h : 1 + (M : ℚ) / (M / (denom d n : ℚ)) = 2 ^ (d ^ n) := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc, castDenom]
      ring
    unfold scaled
    rw [h, castDenom, pow_succ d, pow_mul]

theorem integralPrefix {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∃ M : ℕ, 0 < M ∧ Function.Injective (fun n : ℕ => (scaled M d)^[n] M) ∧
      ∀ i ≤ N, ∃ k : ℕ, (scaled M d)^[i] M = k := by
  refine ⟨denom d N, denomPos hd _, ?_, ?_⟩
  · intro i j he
    simp only [orbitFormula (d := d) (denomPos hd N)] at he
    have ha : (0 : ℚ) < denom d N := by exact_mod_cast denomPos hd N
    have hi : (0 : ℚ) < denom d i := by exact_mod_cast denomPos hd i
    have hj : (0 : ℚ) < denom d j := by exact_mod_cast denomPos hd j
    have hb := (div_eq_div_iff hi.ne' hj.ne').mp he
    apply (denomStrict hd).injective
    have hc := mul_left_cancel₀ ha.ne' hb
    exact_mod_cast hc.symm
  · intro i hi
    obtain ⟨k, hk⟩ := denomDivides (d := d) hi
    refine ⟨k, ?_⟩
    rw [orbitFormula (denomPos hd _)]
    have hp : (0 : ℚ) < denom d i := by exact_mod_cast denomPos hd i
    rw [div_eq_iff hp.ne', mul_comm]
    exact_mod_cast hk

theorem lateUnit {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ P : ℕ, 1 < P ∧ (fun x : ℕ => x ^ d + 1)^[n + 1] 2 = P + 1 ∧
      ∀ p : ℕ, Nat.Prime p → ¬ p ∣ ((fun x : ℕ => x ^ d + 1)^[n + 1] 2 - P) := by
  let F := fun x : ℕ => x ^ d + 1
  have hg : ∀ m : ℕ, 2 ≤ F^[m] 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have ho := one_lt_pow₀ (show 1 < F^[m] 2 by omega) (show d ≠ 0 by omega)
      change 2 ≤ (F^[m] 2) ^ d + 1
      omega
  have h := one_lt_pow₀ (show 1 < F^[n] 2 from hg n) (show d ≠ 0 by omega)
  rw [Function.iterate_succ_apply']
  refine ⟨(F^[n] 2) ^ d, h, rfl, ?_⟩
  intro p hp
  change ¬ p ∣ ((F^[n] 2) ^ d + 1 - (F^[n] 2) ^ d)
  simpa using hp.not_dvd_one

end UniformDynamicalOrbits.Scaling

#print axioms UniformDynamicalOrbits.Scaling.denomPos
#print axioms UniformDynamicalOrbits.Scaling.denomStrict
#print axioms UniformDynamicalOrbits.Scaling.denomDivides
#print axioms UniformDynamicalOrbits.Scaling.castDenom
#print axioms UniformDynamicalOrbits.Scaling.orbitFormula
#print axioms UniformDynamicalOrbits.Scaling.integralPrefix
#print axioms UniformDynamicalOrbits.Scaling.lateUnit
