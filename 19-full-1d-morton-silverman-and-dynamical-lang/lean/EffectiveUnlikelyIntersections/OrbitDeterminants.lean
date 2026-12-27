import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.OrbitDeterminants

variable {I : Type*}

/-- The second-level alphabet has one missing word. -/
theorem missing_word {d : ℕ} (labels : Finset I) (w : I)
    (hw : w ∈ labels) (hcard : labels.card = d^2)
    (size : I → ℝ) (empty : size w = 0) :
    (∑ i ∈ labels, size i)^2 ≤ ((d : ℝ)^2 - 1) * ∑ i ∈ labels, size i ^ 2 := by
  classical
  let s := labels.erase w
  have hs : (s.card : ℝ) = (d : ℝ)^2 - 1 := by
    have h := Finset.card_erase_add_one hw
    rw [hcard] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) size
  have h₁ : ∑ i ∈ s, size i = ∑ i ∈ labels, size i := by
    simpa only [empty, add_zero] using Finset.sum_erase_add _ size hw
  have h₂ : ∑ i ∈ s, size i ^ 2 = ∑ i ∈ labels, size i ^ 2 := by
    have he := Finset.sum_erase_add _ (fun i => size i ^ 2) hw
    rw [empty, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    exact he
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs, h₁, h₂] using h

theorem pairs_in_boxes (labels : Finset I) (size : I → ℝ) :
    ∑ i ∈ labels, size i * (size i - 1) =
      (∑ i ∈ labels, size i ^ 2) - ∑ i ∈ labels, size i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem improvement {d : ℝ} (hd : 2 ≤ d) :
    1 / (2*d^3) ≤ (d-1) / (d^2*(d^2-1)) - 1/d^6 := by
  have hp : 0 < d := by linarith
  have hq : 0 < d^2-1 := by nlinarith
  rw [show (d-1) / (d^2*(d^2-1)) = 1 / (d^2*(d+1)) by
    field_simp
    ring]
  field_simp
  have h₁ : 8 ≤ d^3 := by exact le_trans (by norm_num : (8 : ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hd 3)
  nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ d^3 by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d-1 by linarith), hd]

theorem log_mass {H M T B : ℝ}
    (product : H ≤ 2*M + (2*T+1)*B) (large : (4*T+2)*B ≤ H) :
    H/4 ≤ M := by
  linarith only [product, large]

theorem large_height_contradiction {R M L K : ℝ}
    (hM : R ≤ M) (hL : L ≤ K) (strict : K < R)
    (product : 0 ≤ L - M) : False := by
  linarith only [hM, hL, strict, product]

theorem small_height_contradiction {a n m b : ℝ}
    (hn : 0 < n) (hm : 0 < m) (strict : 8*m*b < n)
    (prod : 0 ≤ n*b - a*(n^2/(4*m))) (half : 1/2 ≤ a) : False := by
  have hp := mul_le_mul_of_nonneg_right half (by positivity : 0 ≤ n^2/(4*m))
  have h : n^2/(4*m) ≤ 2*n*b := by linarith only [prod, hp]
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith only [h, mul_lt_mul_of_pos_left strict hn]

theorem mean_separation {x y H : ℝ} (hx : x ≤ H) (hy : y ≤ H)
    (hH : 0 < H) : (x + y) / (4*H) ≤ 1/2 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

end EffectiveUnlikelyIntersections.OrbitDeterminants

#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.missing_word
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.pairs_in_boxes
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.improvement
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.log_mass
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.large_height_contradiction
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.small_height_contradiction
#print axioms EffectiveUnlikelyIntersections.OrbitDeterminants.mean_separation
