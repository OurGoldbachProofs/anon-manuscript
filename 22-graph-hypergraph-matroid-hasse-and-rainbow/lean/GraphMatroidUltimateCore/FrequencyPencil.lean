import GraphMatroidUltimateCore.FrequencyQuadratic

/-!
For each direction simultaneously sum over all intercepts and both linear
coefficients. A zero quadratic coefficient leaves exactly one zero slope
in each family of linear perturbations.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def frequencyDirection (A B C : K) (s : Option K) : K :=
  match s with
  | none => C
  | some m => A+2*B*m+C*m^2

def frequencyDirectionMain (a : K) : ℤ :=
  if a = 0 then ((p : ℤ)-1)*(p.factorial : ℤ)^2 +
    (p : ℤ)^p * frequencySum (frequencyDelta (p := p))
  else (p : ℤ) * frequencyUnivariate (fun i : K => i^2)

theorem frequencySlope_sum (hp : 3 ≤ p) (a b c : K) :
    ∑ t : K, frequencyUnivariate (fun x => (a/2)*x^2+(t+b)*x+c) =
      frequencyDirectionMain a := by
  have ht : (2 : K) ≠ 0 := by
    have h : ((2 : ℕ) : K) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using h
  rw [frequencyDirectionMain]
  split
  · rename_i h
    subst a
    simp only [zero_div, zero_mul, zero_add]
    have e (t : K) : frequencyUnivariate (fun x => (t+b)*x+c) =
        (p.factorial : ℤ)^2 + if t = -b then
          (p : ℤ)^p * frequencySum (frequencyDelta (p := p)) - (p.factorial : ℤ)^2 else 0 := by
      by_cases h : t = -b
      · rw [ite_eq_left h, eq_neg_iff_add_eq_zero.mp h]
        simp only [zero_mul, zero_add, frequencyConstant_profile, add_sub_cancel]
      · rw [ite_eq_right h, add_zero]
        exact frequencyLinear_profile _ _ (mt eq_neg_iff_add_eq_zero.mpr h)
    simp only [e, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      Fintype.sum_ite_eq']
    ring
  · rename_i h
    simp only [frequencyQuadratic hp (a/2) _ _ (div_ne_zero h ht), sum_const,
      card_univ, ZMod.card, nsmul_eq_mul]

theorem frequencyRestriction_sum (hp : 3 ≤ p) (A B C : K) (l : FrequencyLine p) :
    ∑ u : K, ∑ v : K, frequencySum (frequencyHist
      (fun z : K × K => (A*z.1^2+2*B*z.1*z.2+C*z.2^2)/2 + u*z.1 + v*z.2)
      (frequencyOn l)) =
    (p : ℤ) * frequencyDirectionMain (frequencyDirection A B C l.1) := by
  simp_rw [frequencyLine_hist]
  obtain ⟨s, c⟩ := l
  cases s with
  | none =>
    have h (u : K) : (∑ v : K, frequencyUnivariate
        (fun x : K => (A*c^2+2*B*c*x+C*x^2)/2+u*c+v*x)) =
        frequencyDirectionMain C := by
      rw [← frequencySlope_sum hp C (2*B*c/2) (A*c^2/2+u*c)]
      apply sum_congr rfl
      intro v _
      apply congrArg frequencyUnivariate
      funext x
      ring
    unfold frequencyUnivariate at h
    simp only [frequencyParam, h, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, frequencyDirection]
  | some m =>
    rw [sum_comm]
    have h (v : K) : (∑ u : K, frequencyUnivariate
        (fun x : K => (A*x^2+2*B*x*(c+m*x)+C*(c+m*x)^2)/2+u*x+v*(c+m*x))) =
        frequencyDirectionMain (A+2*B*m+C*m^2) := by
      rw [← frequencySlope_sum hp (A+2*B*m+C*m^2) ((2*B*c+2*C*c*m)/2+v*m) (C*c^2/2+v*c)]
      apply sum_congr rfl
      intro u _
      apply congrArg frequencyUnivariate
      funext x
      ring
    unfold frequencyUnivariate at h
    simp only [frequencyParam, h, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, frequencyDirection]

theorem frequencyDirection_sum (hp : 3 ≤ p) (A B C : K) (s : Option K) :
    ∑ c : K, ∑ u : K, ∑ v : K, frequencySum (frequencyHist
      (fun z : K × K => (A*z.1^2+2*B*z.1*z.2+C*z.2^2)/2 + u*z.1 + v*z.2)
      (frequencyOn (s,c))) =
    (p : ℤ)^2 * frequencyDirectionMain (frequencyDirection A B C s) := by
  simp only [frequencyRestriction_sum hp A B C, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

end GraphMatroidUltimate
