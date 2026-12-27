module
public import LorentzianMatroidExpansion.WalkCascade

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

def avg (z : α → α → ℝ) := ∑ x, ∑ y, G.w x y * z x y

theorem transpose (z : α → α → ℝ) : G.avg (fun x y => z y x) = G.avg z := by
  unfold avg
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.symm x y]

theorem sq_avg (z : α → α → ℝ) (a : α → ℝ) (b : ℝ)
    (hz : ∀ x y, z x y = z y x) (ha : ∀ x, G.deg x * a x = ∑ y, G.w x y * z x y)
    (hb : G.mass * b = G.total a) (hs : G.Spectral 0) :
    2 * G.inner a a ≤ G.avg (fun x y => z x y ^ 2) + G.mass * b ^ 2 := by
  have h1 : G.avg (fun x _ => a x ^ 2) = G.inner a a := by
    simp only [avg, inner, deg, sum_mul, sq, mul_assoc]
  have h2 : G.avg (fun _ y => a y ^ 2) = G.inner a a :=
    (G.transpose (fun x _ => a x ^ 2)).trans h1
  have h3 : G.avg (fun x y => z x y * a x) = G.inner a a := by
    simp only [avg, inner, ha, sum_mul, mul_assoc]
  have h4 : G.avg (fun x y => z x y * a y) = G.inner a a := by
    rw [← G.transpose, ← h3]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [hz y x]
  have h5 : G.avg (fun x y => a x * a y) = G.cross a a := by
    simp only [avg, cross, mul_assoc]
  have h6 : G.avg (fun x _ => a x) = G.mass * b := by
    rw [hb]
    simp only [total, avg, deg, sum_mul]
  have h7 : G.avg (fun _ y => a y) = G.mass * b :=
    (G.transpose (fun x _ => a x)).trans h6
  have h8 : G.avg z = G.mass * b := by simp only [hb, total, ha, avg]
  have h9 : G.avg (fun _ _ => 1) = G.mass := by simp only [avg, mass, deg, mul_one]
  have eq :
      G.avg (fun x y => (z x y - a x - a y + b)^2) =
      G.avg (fun x y => z x y ^ 2) + G.avg (fun x _ => a x ^ 2) + G.avg (fun _ y => a y ^ 2)
        - 2*G.avg (fun x y => z x y * a x) - 2*G.avg (fun x y => z x y * a y)
        + 2*G.avg (fun x y => a x * a y) - 2*b*G.avg (fun x _ => a x)
        - 2*b*G.avg (fun _ y => a y) + 2*b*G.avg z + b^2*G.avg (fun _ _ => 1) := by
    simp only [avg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at eq
  have pos : 0 ≤ G.avg (fun x y => (z x y - a x - a y + b)^2) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (G.nn x y) (sq_nonneg _)
  have hc := hs a
  rw [← hb, show (G.mass*b)^2/G.mass = G.mass * b^2 by
    by_cases h : G.mass = 0
    · simp [h]
    field_simp] at hc
  linarith only [eq, pos, hc]

end Graph

/-- Sum over ordered words of length n. -/
def layer : ℕ → (List α → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (List α → ℝ) → ℝ) (fun f => f [])
    (fun _ prev f => prev (fun s => ∑ x, f (x :: s)))

theorem layer_base (f : List α → ℝ) : layer 0 f = f [] := rfl

theorem layer_succ (n : ℕ) (f : List α → ℝ) :
    layer (n+1) f = layer n (fun s => ∑ x, f (x :: s)) := rfl

theorem layer_le {n : ℕ} {f g : List α → ℝ}
    (h : ∀ s, s.length = n → f s ≤ g s) : layer n f ≤ layer n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [layer_succ, layer_succ]
    exact ih fun s hs => sum_le_sum fun x _ => h (x :: s) (by simp [hs])

theorem layer_eq {n : ℕ} {f g : List α → ℝ}
    (h : ∀ s, s.length = n → f s = g s) : layer n f = layer n g :=
  le_antisymm (layer_le fun s hs => (h s hs).le) (layer_le fun s hs => (h s hs).ge)

theorem layer_add (n : ℕ) (f g : List α → ℝ) :
    layer n (fun s => f s + g s) = layer n f + layer n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [layer_succ, sum_add_distrib, ih]

theorem layer_mul (n : ℕ) (f : List α → ℝ) (b : ℝ) :
    layer n (fun s => b * f s) = b * layer n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [layer_succ, ← mul_sum, ih]

theorem layer_zero (n : ℕ) : layer n (fun _ : List α => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layer_succ, ih]

def Symmetric (f : List α → ℝ) : Prop := ∀ ⦃s t⦄, s.Perm t → f s = f t

namespace Law
variable {r : ℕ} (W : Law α r)

def down (f : List α → ℝ) (s : List α) := (∑ x, W.w (x :: s) * f (x :: s)) / W.w s

def normSq (n : ℕ) (f : List α → ℝ) := layer n (fun s => W.w s * f s ^ 2)

def mean (n : ℕ) (f : List α → ℝ) := layer n (fun s => W.w s * f s)

theorem down_symm {f : List α → ℝ} (hf : Symmetric f) : Symmetric (W.down f) := by
  intro s t h
  simp only [down, W.perm h, W.perm (h.cons _), hf (h.cons _)]

theorem down_mul (f : List α → ℝ) (s : List α) (hs : s.length < r) :
    W.w s * W.down f s = ∑ x, W.w (x :: s) * f (x :: s) := by
  unfold down
  by_cases h : W.w s = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => W.nn (x :: s))).mp
      ((W.balance s hs).trans h)
    simp [h, fun x => hz x (mem_univ _)]
  exact mul_div_cancel₀ _ h

theorem down_mean (f : List α → ℝ) {n : ℕ} (hn : n < r) :
    W.mean n (W.down f) = W.mean (n+1) f :=
  layer_eq fun s hs => W.down_mul f s (by omega)

theorem convex (hc : W.Connected) (hh : W.Hessian) {n : ℕ} (hn : n + 2 ≤ r)
    {f : List α → ℝ} (hf : Symmetric f) :
    2 * W.normSq (n+1) (W.down f) ≤ W.normSq (n+2) f + W.normSq n (W.down (W.down f)) := by
  unfold normSq
  change 2 * layer n (fun s => ∑ x, W.w (x :: s) * W.down f (x :: s) ^ 2) ≤
    layer n (fun s => ∑ x, ∑ y, W.w (y :: x :: s) * f (y :: x :: s) ^ 2) + _
  rw [← layer_mul, ← layer_add]
  apply layer_le
  intro s hs
  have hr : s.length + 2 ≤ r := by omega
  have hl := (W.graph s).sq_avg (fun x y => f (y :: x :: s)) (fun x => W.down f (x :: s))
    (W.down (W.down f) s) (fun x y => hf (List.Perm.swap x y _))
    (fun x => by rw [W.degree s hr]; exact W.down_mul f _ (by simp; omega))
    (by simp only [W.mass s hr, Graph.total, W.degree s hr]; exact W.down_mul _ s (by omega))
    (W.all_links hc hh s hr)
  simp only [Graph.inner, W.degree s hr, W.mass s hr] at hl
  simpa only [Graph.avg, graph, sq, mul_assoc] using hl

theorem poincare (hc : W.Connected) (hh : W.Hessian) {n : ℕ} (hn : n + 1 ≤ r)
    {f : List α → ℝ} (hf : Symmetric f) :
    W.normSq (n+1) f - W.mean (n+1) f ^ 2 ≤
      ((n : ℝ) + 1) * (W.normSq (n+1) f - W.normSq n (W.down f)) := by
  induction n generalizing f with
  | zero =>
    rw [← W.down_mean f (show 0 < r by omega)]
    simp [normSq, mean, layer_base, W.root]
  | succ n ih =>
    have hi := ih (by omega) (W.down_symm hf)
    rw [W.down_mean f (show n+1 < r by omega)] at hi
    have hk := W.convex hc hh hn hf
    push_cast
    linarith only [hi, mul_le_mul_of_nonneg_left hk (show 0 ≤ (n:ℝ)+1 by positivity)]

end Law
end LorentzianMatroidExpansion.Walk

