import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.CriticalDenominators

def critical (d : ℕ) (c : ℚ) (n : ℕ) : ℚ :=
  (fun x : ℚ => x ^ d + c)^[n] 0

def PCF (d : ℕ) (c : ℚ) : Prop := (Set.range (critical d c)).Finite

variable {d p : ℕ} {c : ℚ}

theorem step (d : ℕ) (c : ℚ) (n : ℕ) :
    critical d c (n+1) = critical d c n ^ d + c :=
  Function.iterate_succ_apply' _ _ _

theorem first (hd : 2 ≤ d) (c : ℚ) : critical d c 1 = c := by
  simp [critical, show d ≠ 0 by omega]

theorem negative_place (hc : c.den ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ padicValRat p c < 0 := by
  obtain ⟨p, hp, h⟩ := Nat.exists_prime_and_dvd hc
  have : Fact p.Prime := ⟨hp⟩
  have hn := (dvd_iff_multiplicity_ne_zero c.den_ne_zero).mp h
  have hu := (c.num_or_den_zero_padicVal hp).resolve_right hn
  refine ⟨p, hp, ?_⟩
  rw [padicValRat_def, hu]
  omega

theorem valuation [Fact p.Prime] (hd : 2 ≤ d) (hc : padicValRat p c < 0) (n : ℕ) :
    padicValRat p (critical d c (n+1)) = (d : ℤ)^n * padicValRat p c := by
  have nz : c ≠ 0 := by
    intro h
    simp [h] at hc
  induction n with
  | zero => simp [first hd]
  | succ n ih =>
    have v : padicValRat p (critical d c (n+1) ^ d) =
        (d : ℤ)^(n+1) * padicValRat p c := by
      rw [padicValRat.pow, ih, pow_succ', mul_assoc]
    have lt : padicValRat p (critical d c (n+1) ^ d) < padicValRat p c := by
      rw [v]
      have hl : 1 < (d : ℤ)^(n+1) := one_lt_pow₀ (by omega) (by omega)
      nlinarith
    have hn : critical d c (n+1) ^ d ≠ 0 := by
      intro h
      rw [h, padicValRat.zero] at lt
      omega
    have hs : critical d c (n+1) ^ d + c ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h, padicValRat.neg] at lt
      exact (lt_irrefl _ lt)
    rw [step d c (n+1), padicValRat.add_eq_of_lt hs hn nz lt, v]

theorem valuation_limit [Fact p.Prime] (hd : 2 ≤ d) (hc : padicValRat p c < 0) :
    Filter.Tendsto (fun n => padicValRat p (critical d c n)) Filter.atTop Filter.atBot := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  simp only [valuation hd hc]
  apply Filter.tendsto_atBot.2
  intro b
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (d : ℤ) by omega)).eventually
    (Filter.eventually_ge_atTop (-b))] with n hn
  have hp : 0 ≤ (d : ℤ)^n := by positivity
  change -b ≤ (d : ℤ)^n at hn
  nlinarith [show padicValRat p c ≤ -1 by omega]

theorem integral (hd : 2 ≤ d) (h : PCF d c) : c.den = 1 := by
  by_contra hden
  obtain ⟨p, hp, hv⟩ := negative_place hden
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := (Set.Finite.image (padicValRat p) h).bddBelow
  obtain ⟨n, hn⟩ := ((valuation_limit hd hv).eventually (Filter.eventually_lt_atBot b)).exists
  exact (not_lt.mpr (hb ⟨_, Set.mem_range_self n, rfl⟩)) hn

theorem dyadic_test :
    |(-3/4 : ℚ)| < 2 ∧ ¬PCF 2 (-3/4) ∧
      ∀ n : ℕ, padicValRat 2 (critical 2 (-3/4) (n+1)) = -(2 : ℤ)^(n+1) := by
  have h : padicValRat 2 (-3/4) = -2 := by
    rw [show (-3/4 : ℚ) = -(3 * (2^2)⁻¹) by norm_num, padicValRat.neg,
      padicValRat.mul (by norm_num) (by norm_num), show padicValRat 2 (2^2)⁻¹ = -2 by
        simpa using (padicValRat.self_pow_inv (p := 2) 2)]
    have e : padicValRat 2 3 = 0 := by
      rw [show (3 : ℚ) = ((3 : ℤ) : ℚ) by norm_num, padicValRat.of_int]
      exact_mod_cast padicValInt.eq_zero_of_not_dvd (p := 2) (z := 3) (by decide)
    simp [e]
  refine ⟨by norm_num, fun hh => ?_, fun n => ?_⟩
  · have he := integral (by decide) hh
    norm_num at he
  · rw [valuation (by decide) (show padicValRat 2 (-3/4) < 0 by omega), h, pow_succ]
    norm_num

end EffectivePCFAndArborealGalois.CriticalDenominators

#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.step
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.first
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.negative_place
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.valuation
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.valuation_limit
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.integral
#print axioms EffectivePCFAndArborealGalois.CriticalDenominators.dyadic_test
