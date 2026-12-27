import LogRankSignedRectangleAndTensorSystems.LrsCWeight
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {I : Type} [Fintype I]

-- Directional form of (9)–(10) of Song–Zhang. The second hypothesis is
-- the averaged quadratic cost, already evaluated on the inverse-scaled vector.
theorem tensorDirection {μ g cost : I → ℝ} (hp : ∀ i, 0 ≤ μ i)
    {r u : ℝ} (hg : ∀ i, g i ^ 2 ≤ 16 * r * cost i)
    (hc : r * meanOf μ cost ≤ u ^ 2) :
    meanOf μ (fun i => g i ^ 2) ≤ 16 * u ^ 2 := by
  have ht := meanOf_mono hp hg
  rw [meanOf_scale] at ht
  linarith only [ht, hc]

theorem tensorCrossEstimate {μ g v cost : I → ℝ} (hp : ∀ i, 0 ≤ μ i)
    {r u : ℝ} (hu : 0 ≤ u)
    (hg : ∀ i, g i ^ 2 ≤ 16 * r * cost i) (hc : r * meanOf μ cost ≤ u ^ 2)
    (hv : meanOf μ (fun i => v i ^ 2) ≤ 4) :
    |meanOf μ (fun i => v i * g i)| ≤ 8 * u := by
  refine meanOf_product_bound hp (by positivity) hv (tensorDirection hp hg hc) ?_
  exact le_of_eq (by ring)

-- The two factors can depend on the same draw. No independence assumption enters.
theorem tensorPairFloor {μ f g : I → ℝ} (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    {u : ℝ} (hu : 0 ≤ u)
    (hf : meanOf μ (fun i => (f i - 1) ^ 2) ≤ (2 * u) ^ 2)
    (hg : meanOf μ (fun i => (g i - 1) ^ 2) ≤ (2 * u) ^ 2) :
    1 - 4 * u - 4 * u ^ 2 ≤ meanOf μ (fun i => f i * g i) := by
  have h₁ := (abs_le.mp (meanOf_first_bound hp hm (by positivity) hf)).1
  have h₂ := (abs_le.mp (meanOf_first_bound hp hm (by positivity) hg)).1
  have h₃ := (abs_le.mp (meanOf_product_bound hp (show 0 ≤ 4 * u ^ 2 by positivity)
    hf hg (by exact le_of_eq (by ring)))).1
  have e : (fun i => (f i - 1) * (g i - 1)) =
      fun i => f i * g i - (f i - 1) - (g i - 1) - 1 := by
    funext i
    ring
  rw [e, meanOf_sub, meanOf_sub, meanOf_sub, meanOf_const hm] at h₃
  linarith only [h₁, h₂, h₃]

-- Excludes the two simultaneous lists after pairing the mixed identity.
-- The parameter u is the reciprocal square root of the loss.
theorem simultaneousTensorExclusion {μ f g l q a b c d : I → ℝ}
    (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) {u : ℝ} (hu : 0 ≤ u)
    (ht : 36 * u + 32 * u ^ 2 < 1)
    (hf : meanOf μ (fun i => (f i - 1) ^ 2) ≤ (2 * u) ^ 2)
    (hg : meanOf μ (fun i => (g i - 1) ^ 2) ≤ (2 * u) ^ 2)
    (hl : |meanOf μ l| ≤ 4 * u ^ 2) (hq : |meanOf μ q| ≤ 4 * u ^ 2)
    (ha : |meanOf μ a| ≤ 4 * u ^ 2) (hb : |meanOf μ b| ≤ 8 * u)
    (hc : |meanOf μ c| ≤ 4 * u ^ 2) (hd : |meanOf μ d| ≤ 8 * u) :
    ¬ (∀ i, f i * g i + l i + 2 * q i = 2 * (a i + b i) + 2 * (c i + d i)) := by
  intro he
  have h := congrArg (meanOf μ) (funext he)
  simp only [meanOf_add, meanOf_scale] at h
  have hk := tensorPairFloor hp hm hu hf hg
  linarith only [hk, h, ht, (abs_le.mp hl).1, (abs_le.mp hq).1, (abs_le.mp ha).2,
    (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).2]

theorem tensorLossCertified {u : ℝ} (h : 100000 * u ^ 2 ≤ 1) :
    36 * u + 32 * u ^ 2 < 1 := by
  linarith only [h, sq_nonneg (u - 1 / 300)]

end LogRankSignedRectangleAndTensorSystems
