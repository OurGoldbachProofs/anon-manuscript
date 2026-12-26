import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LocalPower

theorem weightedContraction {ι : Type} (s : Finset ι) (b x : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, b i*x i)^2 ≤ (∑ i ∈ s, b i)*(∑ i ∈ s, b i*(x i)^2) := by
  have h := s.sum_mul_sq_le_sq_mul_sq (fun i => Real.sqrt (b i))
    (fun i => Real.sqrt (b i)*x i)
  have h₁ : ∀ i ∈ s, Real.sqrt (b i)*(Real.sqrt (b i)*x i) = b i*x i := by
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hb i hi)]
  have h₂ : ∀ i ∈ s, Real.sqrt (b i)^2 = b i := fun i hi => Real.sq_sqrt (hb i hi)
  have h₃ : ∀ i ∈ s, (Real.sqrt (b i)*x i)^2 = b i*x i^2 := by
    intro i hi
    rw [mul_pow, h₂ i hi]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_congr rfl h₃] at h
  exact h

theorem allPowers {ι : Type} (s : Finset ι) (b x : ι → ℝ) (k : ℕ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hn : ∑ i ∈ s, b i ≤ 1) :
    (∑ i ∈ s, b i*x i)^(2^k) ≤ ∑ i ∈ s, b i*(x i)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := Finset.sum_nonneg (s := s) (f := fun i => b i*x i)
      (fun i hi => mul_nonneg (hb i hi) (hx i hi))
    rw [pow_succ, pow_mul]
    refine le_trans (pow_le_pow_left₀ (by positivity) ih 2) ?_
    have h := weightedContraction s b (fun i => x i ^ (2^k)) hb
    refine le_trans h ?_
    simp_rw [← pow_mul]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hb i hi) (pow_nonneg (hx i hi) _)) hn

theorem classNorm {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (B : ℝ) (h : ∀ i ∈ s, a i ≤ B) :
    ∑ i ∈ s, (a i)^2 ≤ B * ∑ i ∈ s, |a i| ∨ ∃ i ∈ s, a i < -B := by
  by_cases e : ∃ i ∈ s, a i < -B
  · exact Or.inr e
  push Not at e
  left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨e i hi, h i hi⟩) (abs_nonneg _)

theorem primePowerScale (k : ℕ) (a : ℝ) (h : 4*(k:ℝ)*a ≤ 1) :
    (k:ℝ)*a ≤ 1/4 ∧ (k:ℝ)*a < 1/2 := by constructor <;> linarith

theorem sampleCost (T L : ℝ) (ht : 0 < T) :
    L^2/T^2 * (T+T)*T = 2*L^2 := by field_simp; ring

theorem fixedAmplitude (c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    0 < a/(1+c) ∧ a/(1+c)*c ≤ a := by
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith

theorem exceptionalCount {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (t B : ℝ) (ht : 0 ≤ t) (h : ∑ i ∈ s, f i^2 ≤ B) :
    ((s.filter fun i => t < |f i|).card : ℝ) * t^2 ≤ B := by
  rw [← hcard]
  refine le_trans ?_ h
  exact le_trans (Finset.sum_le_sum fun i hi => by
    obtain ⟨_,h₁⟩ := Finset.mem_filter.mp hi
    simpa only [sq_abs] using pow_le_pow_left₀ ht h₁.le 2)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg (f i))
  where
    hcard : (∑ _i ∈ s.filter (fun i => t < |f i|), t^2) =
        ((s.filter fun i => t < |f i|).card : ℝ) * t^2 := by simp

end LocalPower

#print axioms LocalPower.weightedContraction
#print axioms LocalPower.allPowers
#print axioms LocalPower.classNorm
#print axioms LocalPower.primePowerScale
#print axioms LocalPower.sampleCost
#print axioms LocalPower.fixedAmplitude
#print axioms LocalPower.exceptionalCount
