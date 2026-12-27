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

variable {α : Type*}

theorem deletions_nonneg (s : List α) {g : List α → ℝ} (hg : ∀ u, 0 ≤ g u) :
    0 ≤ deletions g s := by
  induction s generalizing g with
  | nil => exact le_rfl
  | cons x s ih => exact add_nonneg (hg s) (ih (g := fun u => g (x :: u)) (fun u => hg _))

theorem deletions_constant (s : List α) (g : List α → ℝ)
    (hg : ∀ x u, (x :: u).Perm s → g u = 1) : deletions g s = s.length := by
  induction s generalizing g with
  | nil => simp [deletions_nil]
  | cons x s ih =>
    rw [deletions_cons, hg x s (List.Perm.refl _), ih]
    · simp [add_comm]
    intro y u h
    exact hg y (x :: u) ((List.Perm.swap x y u).trans (h.cons x))

theorem deletions_linear (s : List α) (f g : List α → ℝ) (a b : ℝ) :
    deletions (fun u => a * f u + b * g u) s = a * deletions f s + b * deletions g s := by
  induction s generalizing f g with
  | nil => simp [deletions_nil]
  | cons x s ih =>
    simp only [deletions_cons, ih (fun u => f (x :: u)) (fun u => g (x :: u))]
    ring

namespace Law
variable [Fintype α] {r : ℕ} (W : Law α r)

theorem positive {f : List α → ℝ} (hf : ∀ s, 0 ≤ f s) (s : List α) : 0 ≤ W.heat f s := by
  apply div_nonneg _ (by positivity)
  apply deletions_nonneg
  intro u
  exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (W.nn _) (hf _)) (W.nn _)

theorem linear (f g : List α → ℝ) (a b : ℝ) :
    W.heat (fun u => a*f u + b*g u) = fun s => a*W.heat f s + b*W.heat g s := by
  have h : W.down (fun u => a*f u + b*g u) = fun s => a*W.down f s + b*W.down g s := by
    ext s
    simp only [down, mul_add, sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b,
      ← mul_sum]
    ring
  ext s
  simp only [heat, h, deletions_linear]
  ring

theorem stochastic {s : List α} (hs : 0 < s.length) (hr : s.length ≤ r) (hw : 0 < W.w s) :
    W.heat (fun _ => 1) s = 1 := by
  rw [heat, deletions_constant]
  · exact div_self (by positivity)
  intro x u h
  have hl := h.length_eq
  simp only [List.length_cons] at hl
  have hx : 0 < W.w (x :: u) := (W.perm h).symm ▸ hw
  have hu : 0 < W.w u := by
    rw [← W.balance u (by omega)]
    exact lt_of_lt_of_le hx (single_le_sum (fun y _ => W.nn (y :: u)) (mem_univ x))
  simp only [down, mul_one, W.balance u (by omega), div_self hu.ne']

theorem reversible {n : ℕ} (hn : n < r) {f g : List α → ℝ}
    (hf : Symmetric f) (hg : Symmetric g) :
    W.dot (n+1) f (W.heat g) = W.dot (n+1) g (W.heat f) := by
  rw [W.adjoint hn hf, W.adjoint hn hg]
  exact layer_eq fun _ _ => mul_right_comm _ _ _

theorem positive_form {n : ℕ} (hn : n < r) {f : List α → ℝ}
    (hf : Symmetric f) : 0 ≤ W.dot (n+1) f (W.heat f) := by
  rw [W.adjoint hn hf, W.dot_self]
  exact W.norm_nn _ _

end Law
end LorentzianMatroidExpansion.Walk
