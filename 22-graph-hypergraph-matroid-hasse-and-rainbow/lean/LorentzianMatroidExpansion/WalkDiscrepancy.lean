module
public import LorentzianMatroidExpansion.WalkMixing

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

namespace Graph

variable (G : Graph α)

theorem inner_nn (f : α → ℝ) : 0 ≤ G.inner f f := by
  apply sum_nonneg
  intro x _
  rw [mul_assoc]
  exact mul_nonneg (G.deg_nn x) (mul_self_nonneg _)

theorem inner_cs (f g : α → ℝ) : G.inner f g ^ 2 ≤ G.inner f f * G.inner g g := by
  apply cs_scalar (G.inner_nn _) (G.inner_nn _)
  intro a b
  have h := G.inner_nn (fun x => a * f x + b * g x)
  convert h using 1
  simp only [inner, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cross_expand (f g : α → ℝ) (a b : ℝ) :
    G.cross (fun x => a*f x + b*g x) (fun x => a*f x + b*g x) =
    a^2*G.cross f f + 2*a*b*G.cross f g + b^2*G.cross g g := by
  rw [show 2*a*b*G.cross f g = a*b*G.cross f g + a*b*G.cross g f by
    rw [G.cross_symm g f]; ring]
  simp only [cross, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem inner_expand (f g : α → ℝ) (a b : ℝ) :
    G.inner (fun x => a*f x + b*g x) (fun x => a*f x + b*g x) =
    a^2*G.inner f f + 2*a*b*G.inner f g + b^2*G.inner g g := by
  simp only [inner, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def TwoSided (c : ℝ) : Prop :=
  ∀ f, G.total f = 0 → |G.cross f f| ≤ c * G.inner f f

theorem contract {c : ℝ} (hs : G.TwoSided c) (hc : 0 ≤ c)
    {f : α → ℝ} (hf : G.total f = 0) :
    G.inner (G.step f) (G.step f) ≤ c^2 * G.inner f f := by
  let g := G.step f
  have hg : G.total g = 0 := (G.step_total f).trans hf
  have h (a : ℝ) :
      G.cross (fun x => a * f x + 1 * g x) (fun x => a * f x + 1 * g x) ≤
        c * G.inner (fun x => a * f x + 1 * g x) (fun x => a * f x + 1 * g x) ∧
      -(c * G.inner (fun x => a * f x + 1 * g x) (fun x => a * f x + 1 * g x)) ≤
        G.cross (fun x => a * f x + 1 * g x) (fun x => a * f x + 1 * g x) := by
    have hm : G.total (fun x => a * f x + 1 * g x) = 0 := by
      have ht : G.total (fun x => a * f x + 1 * g x) = a * G.total f + G.total g := by
        simp only [total, one_mul, mul_add, sum_add_distrib, mul_left_comm _ a, ← mul_sum]
      rw [ht, hf, hg, mul_zero, zero_add]
    exact (abs_le.mp (hs _ hm)).symm
  have hk : G.cross f g = G.inner g g := by
    rw [G.cross_symm, ← G.inner_step]
  rcases hc.eq_or_lt with hz | hc
  · have hx := (h 1).1
    have hy := (h (-1)).2
    rw [G.cross_expand, hk, ← hz] at hx hy
    rw [← hz]
    change G.inner g g ≤ _
    linarith only [hx, hy]
  have hx := (h c).1
  have hy := (h (-c)).2
  rw [G.cross_expand, G.inner_expand, hk] at hx hy
  change G.inner g g ≤ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [hx, hy]

theorem expander_mixing {c : ℝ} (hs : G.TwoSided c) (hc : 0 ≤ c)
    {f g : α → ℝ} (hf : G.total f = 0) :
    G.cross f g ^ 2 ≤ c^2 * G.inner f f * G.inner g g := by
  rw [G.cross_symm, ← G.inner_step, mul_comm _ (G.inner g g)]
  exact (G.inner_cs g (G.step f)).trans
    (mul_le_mul_of_nonneg_left (G.contract hs hc hf) (G.inner_nn g))

def center (f : α → ℝ) (x : α) := f x - G.total f / G.mass

theorem centered (ht : 0 < G.mass) (f : α → ℝ) : G.total (G.center f) = 0 := by
  have h (a : ℝ) : G.total (fun x => f x - a) = G.total f - G.mass * a := by
    simp only [total, mass, mul_sub, sum_sub_distrib, sum_mul]
  unfold center
  rw [h, mul_div_cancel₀ _ ht.ne', sub_self]

theorem centered_cross (ht : 0 < G.mass) (f g : α → ℝ) :
    G.cross (G.center f) (G.center g) = G.cross f g - G.total f * G.total g / G.mass := by
  have h (u v : α → ℝ) (a : ℝ) :
      G.cross (fun x => u x - a) v = G.cross u v - a * G.total v := by
    rw [G.cross_symm, G.cross_symm u v]
    simp only [cross, total, deg, sum_mul, mul_sub, sum_sub_distrib, mul_sum]
    exact congrArg (_ - ·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  change G.cross (fun x => f x - G.total f / G.mass) (G.center g) = _
  rw [h, G.centered ht, mul_zero, sub_zero, G.cross_symm]
  unfold center
  rw [h, G.cross_symm]
  ring

theorem centered_norm (ht : 0 < G.mass) (f : α → ℝ) :
    G.inner (G.center f) (G.center f) = G.inner f f - G.total f ^ 2 / G.mass := by
  have h (a : ℝ) : G.inner (fun x => f x - a) (fun x => f x - a) =
      G.inner f f - 2 * a * G.total f + a^2 * G.mass := by
    simp only [inner, total, mass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold center
  rw [h]
  field_simp
  ring

/-- The exact mixing bound for sets is obtained with their indicators. -/
theorem discrepancy {c : ℝ} (hs : G.TwoSided c) (hc : 0 ≤ c)
    (ht : 0 < G.mass) (f g : α → ℝ) :
    (G.cross f g - G.total f * G.total g / G.mass) ^ 2 ≤
      c^2 * (G.inner f f - G.total f ^ 2 / G.mass) *
      (G.inner g g - G.total g ^ 2 / G.mass) := by
  rw [← G.centered_cross ht, ← G.centered_norm ht, ← G.centered_norm ht]
  exact G.expander_mixing hs hc (G.centered ht _)

end Graph
end LorentzianMatroidExpansion.Walk
