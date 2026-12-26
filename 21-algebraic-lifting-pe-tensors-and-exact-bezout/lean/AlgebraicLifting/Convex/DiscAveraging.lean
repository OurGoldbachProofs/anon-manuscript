import AlgebraicLifting.Convex.DiscPositivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary averaging argument for the diagonal restriction

For a symmetric matrix H preserving the positive orthant, normalize each row
by its positive sum. This averaging preserves the centered cube. A maximum
on that cube has nonpositive first variation towards its averaged vector.
The strict inequality from proper principal minors contradicts any nonzero
maximizer with nonnegative value.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- The cube cut by the hyperplane orthogonal to the row-sum vector. -/
def centeredCube (w : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc (-1) 1 ∩ {x | x ⬝ᵥ w = 0}

theorem centeredCube_compact (w : ι → ℝ) : IsCompact (centeredCube w) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_id.dotProduct continuous_const)
    continuous_const)

theorem centeredCube_scaled {w x : ι → ℝ} (hx : x ⬝ᵥ w = 0)
    {r : ℝ} (hr : 0 < r) (h : ∀ i, |x i| ≤ r) : r⁻¹ • x ∈ centeredCube w := by
  have h' (i : ι) : |(r⁻¹ • x) i| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
      inv_mul_le_iff₀ hr, mul_one]
    exact h i
  exact ⟨⟨fun i => (abs_le.mp (h' i)).1, fun i => (abs_le.mp (h' i)).2⟩,
    by change (r⁻¹ • x) ⬝ᵥ w = 0; rw [smul_dotProduct, hx, smul_zero]⟩

theorem centeredCube_nonzero_max [Nonempty ι] (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    {x : ι → ℝ} (hx : x ⬝ᵥ H 1 = 0) (hne : x ≠ 0) (hxq : 0 ≤ x ⬝ᵥ H x) :
    ∃ z ∈ centeredCube (H 1), z ≠ 0 ∧
      IsMaxOn (fun y => y ⬝ᵥ H y) (centeredCube (H 1)) z := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  let r := |x i| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hz := centeredCube_scaled hx hr (fun j => (hi j (mem_univ j)).trans
    (le_add_of_nonneg_right zero_le_one))
  obtain ⟨a, ha, hmax⟩ := (centeredCube_compact (H 1)).exists_isMaxOn ⟨_, hz⟩
    (continuous_id.dotProduct H.continuous_of_finiteDimensional).continuousOn
  by_cases he : a = 0
  · subst a
    refine ⟨_, hz, smul_ne_zero (inv_ne_zero hr.ne') hne, ?_⟩
    intro y hy
    change y ⬝ᵥ H y ≤ (r⁻¹ • x) ⬝ᵥ H (r⁻¹ • x)
    apply le_trans (show y ⬝ᵥ H y ≤ 0 ⬝ᵥ H 0 from hmax hy)
    simp only [zero_dotProduct, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (mul_nonneg (inv_nonneg.mpr hr.le) hxq)
  exact ⟨a, ha, he, hmax⟩

theorem centeredCube_variation (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hs : ∀ x y, x ⬝ᵥ H y = y ⬝ᵥ H x) {x y : ι → ℝ}
    (hx : x ∈ centeredCube (H 1)) (hy : y ∈ centeredCube (H 1))
    (hmax : IsMaxOn (fun z => z ⬝ᵥ H z) (centeredCube (H 1)) x) :
    y ⬝ᵥ H x ≤ x ⬝ᵥ H x := by
  have h (t : ℝ) (ht : 0 < t) :
      2 * (y ⬝ᵥ H x) + t * (y ⬝ᵥ H y) ≤ 2 * (x ⬝ᵥ H x) + t * (x ⬝ᵥ H x) := by
    have hp : 0 < 1 + t := by positivity
    have hz : (x + t • y) ⬝ᵥ H 1 = 0 := by
      rw [add_dotProduct, smul_dotProduct, show x ⬝ᵥ H 1 = 0 from hx.2,
        show y ⬝ᵥ H 1 = 0 from hy.2, smul_zero, add_zero]
    have hb (i : ι) : |(x + t • y) i| ≤ 1 + t := by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos ht]
      exact add_le_add (abs_le.mpr ⟨hx.1.1 i, hx.1.2 i⟩)
        (mul_le_of_le_one_right ht.le (abs_le.mpr ⟨hy.1.1 i, hy.1.2 i⟩))
    have hm : ((1 + t)⁻¹ • (x + t • y)) ⬝ᵥ H ((1 + t)⁻¹ • (x + t • y)) ≤ x ⬝ᵥ H x :=
      hmax (centeredCube_scaled hz hp hb)
    rw [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_le_iff₀ hp, inv_mul_le_iff₀ hp] at hm
    simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs x y] at hm
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hm]
  have hl := le_at_zero_of_pos_pencil (f := fun t =>
    2 * (y ⬝ᵥ H x) + t * (y ⬝ᵥ H y)) (g := fun t =>
    2 * (x ⬝ᵥ H x) + t * (x ⬝ᵥ H x)) (by fun_prop) (by fun_prop) h
  linarith only [hl]

theorem centeredCube_average (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hs : ∀ x y, x ⬝ᵥ H y = y ⬝ᵥ H x) (hw : ∀ i, 0 < H 1 i)
    (hp : ∀ x : ι → ℝ, 0 ≤ x → 0 ≤ H x)
    {x : ι → ℝ} (hx : x ∈ centeredCube (H 1)) :
    (fun i => H x i / H 1 i) ∈ centeredCube (H 1) := by
  have hm : Monotone H := by
    intro a b hab
    exact sub_nonneg.mp (by rw [← map_sub]; exact hp _ (sub_nonneg.mpr hab))
  have hlo := hm hx.1.1
  rw [map_neg] at hlo
  refine ⟨⟨fun i => (le_div_iff₀ (hw i)).mpr ?_, fun i => (div_le_iff₀ (hw i)).mpr ?_⟩, ?_⟩
  · simpa only [Pi.neg_apply, Pi.one_apply, neg_one_mul] using hlo i
  · simpa only [Pi.one_apply, one_mul] using hm hx.1.2 i
  change (∑ i, H x i / H 1 i * H 1 i) = 0
  calc
    _ = ∑ i, H x i := sum_congr rfl fun i _ => div_mul_cancel₀ _ (hw i).ne'
    _ = 0 := by rw [← one_dotProduct, hs]; exact hx.2

theorem negative_on_centered [Nonempty ι] (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hs : ∀ x y, x ⬝ᵥ H y = y ⬝ᵥ H x) (hw : ∀ i, 0 < H 1 i)
    (hp : ∀ x : ι → ℝ, 0 ≤ x → 0 ≤ H x)
    (hminor : ∀ x : ι → ℝ, x ⬝ᵥ H 1 = 0 → x ≠ 0 →
      x ⬝ᵥ H x < ∑ i, (H x i) ^ 2 / H 1 i)
    {x : ι → ℝ} (hx : x ⬝ᵥ H 1 = 0) (hne : x ≠ 0) : x ⬝ᵥ H x < 0 := by
  by_contra! hq
  obtain ⟨z, hz, hnz, hm⟩ := centeredCube_nonzero_max H hx hne hq
  have hv := centeredCube_variation H hs hz (centeredCube_average H hs hw hp hz) hm
  refine (not_lt_of_ge hv) ((hminor z hz.2 hnz).trans_eq ?_)
  exact sum_congr rfl fun i _ => by rw [sq, mul_div_right_comm]

end AlgebraicLifting.Convex
