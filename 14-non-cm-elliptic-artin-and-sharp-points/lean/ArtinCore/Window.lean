import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Exponent arithmetic and the two-moment obstruction. -/
namespace ArtinCore

/-- A power gap from the line estimate and the height estimate in dimension g. -/
theorem strict_window {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    (∃ a : ℝ, 1 / 2 + 2 * g * a < 1 ∧ (g - a) * (r + 2) / r < 1) ↔
      4 * g * (g * (r + 2) - r) < r + 2 := by
  have ht : 0 < r + 2 := by positivity
  have hf : 0 < 4 * g := by positivity
  have h : ∀ a : ℝ, 1 / 2 + 2 * g * a < 1 ∧ (g - a) * (r + 2) / r < 1 ↔
      (g * (r + 2) - r) / (r + 2) < a ∧ a < 1 / (4 * g) := by
    intro a
    rw [div_lt_iff₀ hr, div_lt_iff₀ ht, lt_div_iff₀ hf]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp_rw [h]
  have hb : ∀ x y : ℝ, (∃ a, x < a ∧ a < y) ↔ x < y :=
    fun _ _ => ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂, exists_between⟩
  rw [hb, div_lt_div_iff₀ ht hf]
  constructor <;> intro he <;> linarith

theorem elliptic_cut {r : ℝ} (hr : 0 < r) :
    (∃ a : ℝ, 1 / 2 + 2 * 1 * a < 1 ∧ (1 - a) * (r + 2) / r < 1) ↔ 6 < r := by
  rw [strict_window (by norm_num) hr]
  constructor <;> intro h <;> linarith

theorem surface_cut {r : ℝ} (hr : 0 < r) :
    ¬∃ a : ℝ, 1 / 2 + 2 * 2 * a < 1 ∧ (2 - a) * (r + 2) / r < 1 := by
  rw [strict_window (by norm_num) hr]
  linarith

theorem mean_square_threshold {r σ : ℝ} (hr : 0 < r) :
    1 / 2 + (2 - σ / 2) * (2 / (r + 2)) < 1 ↔ (6 - r) / 2 < σ := by
  have ht : 0 < r + 2 := by positivity
  rw [← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Sharpness in integral powers, with s = u^3. -/
theorem atom {u d : ℝ} (hu : 0 < u) :
    (d / u ^ 6) ^ 2 * (d * u ^ 4) ^ 3 = d ^ 5 := by
  field_simp

/-- A finite version of the torsion enhancement. Each logarithmic cost
is charged once per torsion translate, with the same bound on each. -/
theorem translate_budget {ι T : Type} [Fintype ι] [Fintype T]
    (weight cost : ι → ℝ) (load : ι → T → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hc : ∀ i t, load i t ≤ cost i) :
    (∑ i, weight i * ∑ t, load i t) ≤
      (Fintype.card T : ℝ) * ∑ i, weight i * cost i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : ∑ t, load i t ≤ ∑ _ : T, cost i :=
    Finset.sum_le_sum fun t _ => hc i t
  apply (mul_le_mul_of_nonneg_left h (hw i)).trans
  simp [mul_left_comm]

/-- No division by zero in the torsion correction. -/
theorem torsion_gain {t u B : ℝ} (ht : 0 < t) (hu : u ^ 3 = t) :
    (t * B / u ^ 4) ^ 3 * t = B ^ 3 := by
  subst t
  have h : u ≠ 0 := by
    intro he
    rw [he] at ht
    norm_num at ht
  field_simp


/-- Weighted AM-GM in the normalization x = s^(2/3). -/
theorem young_five {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    5 ≤ 2 * (t ^ 3 * (1 / x ^ 3)) + 3 * ((1 / t ^ 2) * x ^ 2) := by
  have hp : 0 ≤ (x - t) ^ 2 * (3 * x ^ 3 + 6 * x ^ 2 * t + 4 * x * t ^ 2 + 2 * t ^ 3) :=
    by positivity
  field_simp
  linarith only [hp]

theorem combine_moments {ι : Type} [Fintype ι] (w x : ι → ℝ) (A t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (hneg : ∑ i, w i * (1 / x i ^ 3) ≤ A)
    (hpos : ∑ i, w i * x i ^ 2 ≤ A * t ^ 5) :
    ∑ i, w i ≤ A * t ^ 3 := by
  have h : 5 * (∑ i, w i) ≤
      (2 * t ^ 3) * (∑ i, w i * (1 / x i ^ 3)) +
      (3 * (1 / t ^ 2)) * (∑ i, w i * x i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (young_five (hx i) ht) (hw i)]
  have h' := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hneg (by positivity))
    (mul_le_mul_of_nonneg_left hpos (by positivity)))
  have he : 2 * t ^ 3 * A + 3 * (1 / t ^ 2) * (A * t ^ 5) = 5 * (A * t ^ 3) := by
    field_simp
    norm_num
  rw [he] at h'
  linarith

end ArtinCore

#print axioms ArtinCore.strict_window
#print axioms ArtinCore.elliptic_cut
#print axioms ArtinCore.surface_cut
#print axioms ArtinCore.mean_square_threshold
#print axioms ArtinCore.atom
#print axioms ArtinCore.translate_budget
#print axioms ArtinCore.torsion_gain
#print axioms ArtinCore.young_five
#print axioms ArtinCore.combine_moments
