import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LayeredMoments

/-- Extend exactly one nonnegative coefficient of a frequency relation. -/
theorem freeCoordinate {ι : Type} (s : Finset ι) (u v c : ι → ℝ)
    (h : ∀ i ∈ s, u i ≤ v i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, u i*c i ≤ ∑ i ∈ s, v i*c i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hc i hi)

theorem layerSize {ι : Type} (s : Finset ι) (b : ι → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (hb : ∀ i ∈ s, u ≤ b i) :
    (s.card:ℝ)*u^2 ≤ ∑ i ∈ s, (b i)^2 := by
  simpa using Finset.sum_le_sum (s:=s)
    (fun i hi => pow_le_pow_left₀ hu (hb i hi) 2)

theorem layerMass {ι : Type} (s : Finset ι) (b w : ι → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (hb : ∀ i ∈ s, u ≤ b i) :
    (∑ i ∈ s, w i)^2*u^2 ≤
      (∑ i ∈ s, (b i)^2) * ∑ i ∈ s, (w i)^2 := by
  have a : (∑ i ∈ s, w i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (w i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
  calc
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, (w i)^2)*u^2 :=
      mul_le_mul_of_nonneg_right a (sq_nonneg _)
    _ = ((s.card:ℝ)*u^2) * ∑ i ∈ s, (w i)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (layerSize s b u hu hb) (by positivity)

theorem chainBudget (m e c : ℕ) (hc : c ≤ e) (he : e ≤ m) :
    2*m-(e+c) ≤ 4*(m-c) := by omega

theorem absorbMoment (x a z : ℝ) (p : ℕ) (hx : 0 ≤ x)
    (h : x^(p+1) ≤ a*x^p+z) : x ≤ 2*a ∨ x^(p+1) ≤ 2*z := by
  by_cases h' : x ≤ 2*a
  · exact Or.inl h'
  right
  have b := mul_le_mul_of_nonneg_right (le_of_not_ge h') (pow_nonneg hx p)
  rw [pow_succ] at h ⊢
  linarith

/-- Two competing costs on a layer of mass exp(-t), with p twice k. -/
theorem adaptiveChoice (l t k : ℝ) (ht : 0 < t) (hl : 2*t ≤ l)
    (hk : 3*l ≤ 2*k*t) (hk' : 2*k*t ≤ 3*l+2*t) :
    l-k*t ≤ -(2*k*t)/8 ∧ -2*l+(k-1)*t ≤ -(2*k*t)/8 := by
  constructor <;> linarith

theorem middleLayer (l t : ℝ) (h : l ≤ 2*t) (h' : t ≤ l) :
    l-3*t ≤ -l/2 ∧ -2*l+2*t ≤ 0 := by constructor <;> linarith

theorem cutoff (l r t : ℝ) (h : 8*t = 4*l+r) :
    l-t = (4*l-r)/8 ∧ (2*l-r+2*t)/6 = (4*l-r)/8 := by
  constructor <;> linarith

theorem logConversion (x m r : ℝ) (h : 2*m = 4*x-r) :
    m/8 = (4*x-r)/16 := by linarith

end LayeredMoments
#print axioms LayeredMoments.freeCoordinate
#print axioms LayeredMoments.layerSize
#print axioms LayeredMoments.layerMass
#print axioms LayeredMoments.chainBudget
#print axioms LayeredMoments.absorbMoment
#print axioms LayeredMoments.adaptiveChoice
#print axioms LayeredMoments.middleLayer
#print axioms LayeredMoments.cutoff
#print axioms LayeredMoments.logConversion
