import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SpacedSampling

theorem fourthPower {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, (f i)^4 := by
  have cs (g : ι → ℝ) : (∑ i ∈ s, g i)^2 ≤ s.card * ∑ i ∈ s, (g i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) g
  calc
    _ = ((∑ i ∈ s, f i)^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, (f i)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs f) 2
    _ = (s.card:ℝ)^2 * (∑ i ∈ s, (f i)^2)^2 := mul_pow _ _ _
    _ ≤ (s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i ∈ s, ((f i)^2)^2) :=
      mul_le_mul_of_nonneg_left (cs (fun i => (f i)^2)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

theorem fourthExpansion (n p v : ℝ) (hn : 0 < n) (hp : 0 < p) (hv : 0 < v) :
    n^2 / (p^4 * v^2) * p^3 * (1+p/(n*v)) *
      (n*v*(p*v^2)^2 + (p*v^2)^4) =
    n^3*p*v^3 + n^2*p^3*v^6 + n^2*p^2*v^2 + n*p^4*v^5 := by
  field_simp
  ring

theorem exponentBounds (d p v : ℝ) (hp : p ≤ 2*d) (hv : v ≤ 0) (hd : d < 1/3) :
    3+p+3*v < 4 ∧ 2+3*p+6*v < 4 ∧ 2+2*p+2*v < 4 ∧ 1+4*p+5*v < 4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem endpoint (d : ℝ) : (∀ p : ℝ, p ≤ 2*d → 2+3*p < 4) ↔ d < 1/3 := by
  constructor
  · intro h
    linarith [h (2*d) le_rfl]
  · intro h p hp
    linarith

theorem level :
    (71/252:ℚ) < 2/7 ∧ (2/7:ℚ) < 3/10 ∧ (3/10:ℚ) < 333/1000 ∧
    (2+6*(333/1000:ℚ))/4 = 1999/2000 := by norm_num

theorem bonferroni (k : ℕ) :
    (if k = 0 then (1:ℤ) else 0) ≥
    1 - (k:ℤ) + (k:ℤ)*((k:ℤ)-1)/2 - (k:ℤ)*((k:ℤ)-1)*((k:ℤ)-2)/6 := by
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num
  have u : (0:ℤ) ≤ ((k:ℤ)-1)*((k:ℤ)-2)*((k:ℤ)-3) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have w : 6 - 6*(k:ℤ) + 3*((k:ℤ)*((k:ℤ)-1)) ≤ (k:ℤ)*((k:ℤ)-1)*((k:ℤ)-2) := by
    linarith
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  omega

theorem bracket :
    (91/100:ℚ) < 22773/25000 ∧ (22773/25000:ℚ) - 91/100 = 23/25000 ∧
    (23/25000:ℚ) < 1/1000 ∧ (21/22:ℚ) > 23/25 := by norm_num

theorem lossPolynomial (s : ℝ) :
    25*(s-1)-10*(s*(s-1)/2)+3*((s-1)*(s-2)*(s-3)/6) =
      (s-1)*(s-7)*(s-8)/2 := by ring

theorem switchSign (s : ℕ) (hs : 6 ≤ s) (j k : ℝ)
    (hj : j ≤ (s:ℝ)*((s:ℝ)-1)/2)
    (hk : ((s:ℝ)-1)*((s:ℝ)-2)*((s:ℝ)-3)/6 ≤ k) :
    1-(s:ℝ)+2/5*j-3/25*k ≤ 0 := by
  have hu : (6:ℝ) ≤ s := by exact_mod_cast hs
  have pos : 0 ≤ ((s:ℝ)-7)*((s:ℝ)-8) := by
    rcases show s ≤ 7 ∨ 8 ≤ s by omega with h | h
    · have h' : (s:ℝ) ≤ 7 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (8:ℝ) ≤ s := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  linarith [mul_nonneg (show 0 ≤ (s:ℝ)-1 by linarith) pos,lossPolynomial s]

theorem fiveFactors (j k : ℝ) (h : j+k=10) :
    1-5+2/5*j-3/25*k = -(13/25)*k := by linarith

theorem signedTransfer (p short long corr avg residual floor : ℝ)
    (id : p ≥ short+corr) (base : floor ≤ long+avg)
    (err : residual ≤ (short-long)+(corr-avg)) : floor+residual ≤ p := by
  linarith

end SpacedSampling
#print axioms SpacedSampling.fourthPower
#print axioms SpacedSampling.fourthExpansion
#print axioms SpacedSampling.exponentBounds
#print axioms SpacedSampling.endpoint
#print axioms SpacedSampling.level
#print axioms SpacedSampling.bonferroni
#print axioms SpacedSampling.bracket
#print axioms SpacedSampling.lossPolynomial
#print axioms SpacedSampling.switchSign
#print axioms SpacedSampling.fiveFactors
#print axioms SpacedSampling.signedTransfer
