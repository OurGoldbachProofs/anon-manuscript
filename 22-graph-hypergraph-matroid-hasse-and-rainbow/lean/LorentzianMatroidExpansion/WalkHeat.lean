module
public import LorentzianMatroidExpansion.WalkVariance

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*}

/-- Sum over deletions of one position, counted with multiplicity. -/
def deletions (g : List α → ℝ) (s : List α) : ℝ :=
  List.rec (motive := fun _ => (List α → ℝ) → ℝ) (fun _ => 0)
    (fun x t prev f => f t + prev (fun u => f (x :: u))) s g

theorem deletions_nil (g : List α → ℝ) : deletions g [] = 0 := rfl

theorem deletions_cons (g : List α → ℝ) (x : α) (s : List α) :
    deletions g (x :: s) = g s + deletions (fun u => g (x :: u)) s := rfl

theorem fixed_head {f : List α → ℝ} (hf : Symmetric f) (x : α) :
    Symmetric (fun s => f (x :: s)) :=
  fun _ _ h => hf (h.cons x)

theorem deletions_symm {g : List α → ℝ} (hg : Symmetric g) :
    Symmetric (deletions g) := by
  intro s t h
  induction h generalizing g with
  | nil => rfl
  | cons x h ih => simp only [deletions_cons, hg h, ih (fixed_head hg x)]
  | swap x y s =>
    have h : (fun u => g (x :: y :: u)) = fun u => g (y :: x :: u) :=
      funext fun u => hg (List.Perm.swap y x u)
    simp only [deletions_cons, h]
    ring
  | trans _ _ ih ik => exact (ih hg).trans (ik hg)

variable [Fintype α]

theorem layer_sum (n : ℕ) (f : α → List α → ℝ) :
    layer n (fun s => ∑ x, f x s) = ∑ x, layer n (f x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [layer_succ]
    rw [← ih (fun x s => ∑ y, f x (y :: s))]
    exact layer_eq fun _ _ => sum_comm

theorem delete_integral (n : ℕ) {f : List α → ℝ} (hf : Symmetric f) (g : List α → ℝ) :
    layer n (fun s => f s * deletions g s) =
      (n : ℝ) * layer n (fun s => f s * g s.tail) := by
  induction n generalizing f g with
  | zero => simp [layer_base, deletions_nil]
  | succ n ih =>
    rw [layer_succ, layer_succ]
    simp only [deletions_cons, List.tail_cons, mul_add, sum_add_distrib, layer_add]
    rw [layer_sum n (fun x s => f (x :: s) * deletions (fun u => g (x :: u)) s)]
    simp only [ih (fixed_head hf _), ← mul_sum]
    rw [← layer_sum n (fun x s => f (x :: s) * g (x :: s.tail))]
    cases n with
    | zero => simp
    | succ n =>
      have h : layer (n+1) (fun s => ∑ x, f (x :: s) * g (x :: s.tail)) =
          layer (n+1) (fun s => ∑ x, f (x :: s) * g s) := by
        rw [layer_succ, layer_succ]
        apply layer_eq
        intro s _
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          simp only [List.tail_cons, hf (List.Perm.swap x y s)]
      rw [h]
      push_cast
      ring

namespace Law
variable {r : ℕ} (W : Law α r)

/-- The heat bath first deletes a uniformly chosen coordinate, then
resamples the missing value conditionally on the remaining coordinates. -/
def heat (f : List α → ℝ) (s : List α) := deletions (W.down f) s / (s.length : ℝ)

def dot (n : ℕ) (f g : List α → ℝ) := layer n (fun s => W.w s * f s * g s)

theorem heat_symm {f : List α → ℝ} (hf : Symmetric f) : Symmetric (W.heat f) := by
  intro s t h
  rw [heat, heat, deletions_symm (W.down_symm hf) h, h.length_eq]

theorem adjoint {n : ℕ} (hn : n < r) {f : List α → ℝ} (hf : Symmetric f)
    (g : List α → ℝ) :
    W.dot (n+1) f (W.heat g) = W.dot n (W.down f) (W.down g) := by
  have hs : Symmetric (fun s => W.w s * f s) := by
    intro s t h
    simp only [W.perm h, hf h]
  calc
    _ = (((n : ℝ) + 1)⁻¹) * layer (n+1)
          (fun s => (W.w s * f s) * deletions (W.down g) s) := by
      rw [← layer_mul]
      apply layer_eq
      intro s h
      rw [heat, h, Nat.cast_add, Nat.cast_one]
      ring
    _ = layer (n+1) (fun s => W.w s * f s * W.down g s.tail) := by
      rw [delete_integral (n+1) hs, Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ (by positivity)]
    _ = _ := by
      rw [layer_succ]
      apply layer_eq
      intro s h
      rw [W.down_mul f s (by omega), sum_mul]
      simp

theorem dot_self (n : ℕ) (f : List α → ℝ) : W.dot n f f = W.normSq n f := by
  simp only [dot, normSq, sq, mul_assoc]

theorem alov {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) :
    W.dot (n+1) f (W.heat f) ≤
      (1 - 1/((n : ℝ)+1)) * W.normSq (n+1) f + W.mean (n+1) f ^ 2 / ((n:ℝ)+1) := by
  rw [W.adjoint hn hf, W.dot_self]
  have h := W.poincare hc hh hn hf
  field_simp
  linarith only [h]

/-- A Poincaré bound with any nonnegative gap gives the Cheeger lower bound.
The normalization is the stationary mass of the starting event. -/
theorem conductance_of_gap {k : ℕ} {γ : ℝ} (hg : 0 ≤ γ)
    (gap : ∀ g : List α → ℝ, Symmetric g →
      γ * (W.normSq k g - W.mean k g ^ 2) ≤ W.normSq k g - W.dot k g (W.heat g))
    {f : List α → ℝ} (hf : Symmetric f) (hi : ∀ s, f s = 0 ∨ f s = 1)
    (hp : 0 < W.mean k f) (hs : W.mean k f ≤ 1/2) :
    γ / 2 ≤ (W.mean k f - W.dot k f (W.heat f)) / W.mean k f := by
  have h : W.normSq k f = W.mean k f := by
    apply layer_eq
    intro s _
    rcases hi s with e|e <;> simp [e]
  have b := gap f hf
  rw [h] at b
  apply (le_div_iff₀ hp).mpr
  linarith only [b, mul_le_mul_of_nonneg_left hs (mul_nonneg hg hp.le)]

theorem conductance {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) (hi : ∀ s, f s = 0 ∨ f s = 1)
    (hp : 0 < W.mean (n+1) f) (hs : W.mean (n+1) f ≤ 1/2) :
    1 / (2*((n:ℝ)+1)) ≤
      (W.mean (n+1) f - W.dot (n+1) f (W.heat f)) / W.mean (n+1) f := by
  rw [show (1 : ℝ) / (2*((n:ℝ)+1)) = 1/((n:ℝ)+1)/2 by field_simp]
  apply W.conductance_of_gap (by positivity) _ hf hi hp hs
  intro g hg
  have h := W.alov hn hc hh hg
  field_simp at h ⊢
  linarith only [h]

end Law
end LorentzianMatroidExpansion.Walk
