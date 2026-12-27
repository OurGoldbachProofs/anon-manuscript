module

public import EffectiveRothLehmerAndPisot.SmythWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


/-- The intermediate nonzero term cannot be ignored. A single rational choice
of weights suffices to exclude it strictly above the plastic threshold. -/
lemma smEarly_contradiction {M u v v' w w' t : ℝ} (hm : M^2 < 509/290)
    (h1 : 1+(u+t)^2+v^2+w^2 ≤ M^2 * (1+t^2+(-1)^2+t^2))
    (h2 : 1+(u+t)^2+v'^2+w'^2 ≤ M^2 * (1+t^2+1^2+(-t)^2))
    (hv : v'-v=1) (ht : t^2=25/4) (hw : 121 ≤ (u+t+w-w')^2) : False := by
  have hv' : 1 ≤ 2 * (v^2 + v'^2) := by
    nlinarith only [congrArg (· ^ 2) hv, sq_nonneg (v'+v)]
  have hw' : 121 ≤ 5 * ((u+t)^2 + (w^2 + w'^2)/2) := by
    linear_combination hw + (1/4)*sq_nonneg (4*(u+t)-(w-w')) + (5/4)*sq_nonneg (w+w')
  rw [ht] at h1
  rw [neg_sq, ht] at h2
  linarith only [h1, h2, hv', hw', hm]

lemma smEarly_gap {M : ℝ} {f g : PowerSeries ℂ} (hf : SmBound M f) (hg : SmBound M g)
    (hf0 : smRe f 0 = 1) (hg0 : smRe g 0 = 1) (hm : M^2 < 509/290)
    {i k : ℕ} (hi : 0 < i) (hik : i < k)
    (he : ∀ n < k, smRe f n = smRe g n) (hk : smRe f k - smRe g k = 1)
    {b : ℤ} (hb : b ≠ 0)
    (hgap : smRe f (i+k) - smRe g (i+k) - smRe g i = b) : False := by
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, t^2 = 25/4 ∧ 121 ≤ ((b : ℝ) + 4*t)^2 := by
    rcases lt_or_gt_of_ne hb with hb | hb
    · have h : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
      exact ⟨-5/2, by norm_num, by nlinarith only [h]⟩
    · have h : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      exact ⟨5/2, by norm_num, by nlinarith only [h]⟩
  have h := smWindow_bound hf hf0 hi hik t (-1) t
  rw [he i hik, he (k-i) (by omega)] at h
  refine smEarly_contradiction hm h (smWindow_bound hg hg0 hi hik t 1 (-t)) ?_ ht ?_
  · linarith only [hk]
  · convert ht' using 2
    linear_combination hgap + t*hk

lemma smCoeff_strict {M : ℝ} {f : PowerSeries ℂ} (hf : SmBound M f)
    (hf0 : smRe f 0 = 1) (hm : M^2 < 509/290) {k : ℕ} (hk : 0 < k) :
    -1 < smRe f k ∧ smRe f k < 1 := by
  have h := smTriple hf hf0 hk 0 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_one] at h
  constructor <;> nlinarith only [h, hm, sq_nonneg (smRe f (k+k))]

#print axioms smEarly_contradiction
#print axioms smEarly_gap
#print axioms smCoeff_strict

end
end EffectiveRothLehmerAndPisot
