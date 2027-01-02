module
public import SparseProgressionsJ4.CoreLemmasDyadic
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

-- In logarithmic coordinates P = λ^(-a), z = λ^d, and ℓ = 2k.
def branch (a d : ℝ) (k : ℕ) :=
  min ((1-a+2*k*d)/(2*k+1)) (2*a-2*k*d)

theorem chooseMoment (a d : ℝ) (ha : 4/5 ≤ a) (hd : 2/5 ≤ d) (hd' : d ≤ 3/5) :
    ∃ k : ℕ, 1 ≤ k ∧ 1/5+(d-2/5)/4 ≤ branch a d k := by
  obtain ⟨k,hk,hl,hu⟩ := exponentCover hd hd' ha
  exact ⟨k,hk,le_min ((le_div_iff₀ (by positivity)).mpr (by linarith)) (by linarith)⟩

def innerDecay : ℝ := (1/2:ℝ)^(1/4:ℝ)

theorem groupProjection {lam a D C : ℝ} (hp : 0 < lam) (hq : lam ≤ 1)
    (ha : 4/5 ≤ a) (hD : 0 ≤ D) (hc : 0 ≤ C) (n : ℕ) (d B : ℕ → ℝ)
    (rangeD : ∀ i < n, 2/5 ≤ d i ∧ d i ≤ 3/5)
    (levels : ∀ i < n, lam^(d i-2/5) = (1/2:ℝ)^i)
    (projection : ∀ i < n, ∀ k : ℕ, 1 ≤ k →
      B i ≤ C*D*lam^(branch a (d i) k)) :
    ∑ i ∈ Finset.range n, B i ≤ C*D*lam^(1/5:ℝ)/(1-innerDecay) := by
  have hr : 0 < innerDecay := by unfold innerDecay; positivity
  have ht : innerDecay < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  apply groupSum hr.le ht (by positivity)
  intro i hi
  obtain ⟨k,hk,hb⟩ := chooseMoment a (d i) ha (rangeD i hi).1 (rangeD i hi).2
  apply (projection i hi k hk).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hq hb)
    (show 0 ≤ C*D by positivity)).trans
  rw [Real.rpow_add hp, div_eq_mul_one_div (d i-2/5), Real.rpow_mul hp.le,
    levels i hi, innerDecay, ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), mul_comm (i:ℝ), mul_assoc (C*D)]

theorem levelFromProjection {τ a C : ℝ} (hp : 0 < τ) (hq : τ ≤ 1)
    (ha : 4/5 ≤ a) (hc : 0 ≤ C) (n : ℕ) (d B : ℕ → ℝ)
    (rangeD : ∀ i < n, 2/5 ≤ d i ∧ d i ≤ 3/5)
    (levels : ∀ i < n, (τ/Real.log (3/τ))^(d i-2/5) = (1/2:ℝ)^i)
    (projection : ∀ i < n, ∀ k : ℕ, 1 ≤ k →
      B i ≤ C*Real.log (3/τ)*(τ/Real.log (3/τ))^(branch a (d i) k)) :
    ∑ i ∈ Finset.range n, B i ≤ C/(1-innerDecay)*rate τ := by
  have hl : 1 ≤ Real.log (3/τ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    rw [le_div_iff₀ hp]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl' : 0 < Real.log (3/τ) := by linarith
  have he := groupProjection (div_pos hp hl') (div_le_one_of_le₀ (hq.trans hl) hl'.le)
    ha hl'.le hc n d B rangeD levels projection
  rw [← rateIdentity hp hq]
  exact he.trans (le_of_eq (by ring))

theorem projectionBands {β : Type} (s : Finset β) (bin : β → ℕ) (x : β → ℝ)
    (v C : ℝ) (hv : 0 < v) (h : v ≤ 1) (hc : 0 ≤ C)
    (n : ℕ → ℕ) (a : ℕ → ℝ) (d B : ℕ → ℕ → ℝ)
    (decomp : ∀ i, ∑ j ∈ s with bin j = i, x j^2 ≤ ∑ t ∈ Finset.range (n i), B i t)
    (large : ∀ i, 4/5 ≤ a i)
    (rangeD : ∀ i t, t < n i → 2/5 ≤ d i t ∧ d i t ≤ 3/5)
    (levels : ∀ i t, t < n i → let τ := v/2^i
      (τ/Real.log (3/τ))^(d i t-2/5) = (1/2:ℝ)^t)
    (projection : ∀ i t, t < n i → ∀ k : ℕ, 1 ≤ k → let τ := v/2^i
      B i t ≤ C*Real.log (3/τ)*(τ/Real.log (3/τ))^(branch (a i) (d i t) k)) :
    BandInput s bin x v (C/(1-innerDecay)) := by
  constructor
  intro i
  have hq : v/2^i ≤ 1 := div_le_one_of_le₀
    (h.trans (one_le_pow₀ (by norm_num))) (by positivity)
  exact (decomp i).trans (levelFromProjection (by positivity) hq (large i) hc
    (n i) (d i) (B i) (rangeD i) (levels i) (projection i))

end
end SparseProgressionsJ4
