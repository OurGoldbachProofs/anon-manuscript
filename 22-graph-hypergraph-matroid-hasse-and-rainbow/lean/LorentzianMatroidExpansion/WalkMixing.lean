module
public import LorentzianMatroidExpansion.WalkHeat

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

theorem layer_nonneg {n : ℕ} {f : List α → ℝ}
    (h : ∀ s, s.length = n → 0 ≤ f s) : 0 ≤ layer n f := by
  rw [← layer_zero (α := α) n]
  exact layer_le h

theorem cs_scalar {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, 0 ≤ x^2*a + 2*x*y*c + y^2*b) : c^2 ≤ a*b := by
  rcases ha.eq_or_lt with hz | hp
  · rcases hb.eq_or_lt with hw | hq
    · rw [← hz, ← hw] at h ⊢
      linarith only [h 1 (-c)]
    apply le_of_mul_le_mul_left _ hq
    linarith only [h b (-c)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h (-c) a]

namespace Law
variable {r : ℕ} (W : Law α r)

theorem norm_nn (n : ℕ) (f : List α → ℝ) : 0 ≤ W.normSq n f :=
  layer_nonneg fun s _ => mul_nonneg (W.nn s) (sq_nonneg _)

theorem cauchy (n : ℕ) (f g : List α → ℝ) :
    W.dot n f g ^ 2 ≤ W.normSq n f * W.normSq n g := by
  apply cs_scalar (W.norm_nn n f) (W.norm_nn n g)
  intro x y
  simp only [normSq, dot, ← layer_mul, ← layer_add]
  apply layer_nonneg
  intro s _
  convert mul_nonneg (W.nn s) (sq_nonneg (x * f s + y * g s)) using 1
  ring

theorem stationary {n : ℕ} (hn : n < r) (f : List α → ℝ) :
    W.mean (n+1) (W.heat f) = W.mean (n+1) f := by
  have ht : W.mean (n+1) (W.heat f) = W.dot (n+1) (fun _ => 1) (W.heat f) := by
    simp only [mean, dot, mul_one]
  rw [ht, W.adjoint hn (by intro s t h; rfl), ← W.down_mean f hn]
  apply layer_eq
  intro s hs
  rw [W.down_mul _ s (by omega)]
  simp only [mul_one, W.balance s (by omega)]

theorem down_gap {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) (h0 : W.mean (n+1) f = 0) :
    W.normSq n (W.down f) ≤ (1 - 1/((n : ℝ)+1)) * W.normSq (n+1) f := by
  have h := W.alov hn hc hh hf
  rw [W.adjoint hn hf, W.dot_self, h0] at h
  simpa using h

theorem contract {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) (h0 : W.mean (n+1) f = 0) :
    W.normSq (n+1) (W.heat f) ≤ (1 - 1/((n : ℝ)+1))^2 * W.normSq (n+1) f := by
  let c := 1 - 1/((n:ℝ)+1)
  have hc' : 0 ≤ c := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
  have hx := W.down_gap hn hc hh hf h0
  have hy := W.down_gap hn hc hh (W.heat_symm hf) ((W.stationary hn f).trans h0)
  have hp : W.normSq (n+1) (W.heat f) ^ 2 ≤
      (c * W.normSq (n+1) (W.heat f)) * (c * W.normSq (n+1) f) := by
    nth_rw 1 [← W.dot_self, W.adjoint hn (W.heat_symm hf)]
    exact (W.cauchy n (W.down (W.heat f)) (W.down f)).trans
      (mul_le_mul hy hx (W.norm_nn _ _) (mul_nonneg hc' (W.norm_nn _ _)))
  rcases (W.norm_nn (n+1) (W.heat f)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) (W.norm_nn _ _)
  apply le_of_mul_le_mul_left _ h
  unfold c at hp
  linarith only [hp]

def evolve (f : List α → ℝ) : ℕ → List α → ℝ :=
  Nat.rec (motive := fun _ => List α → ℝ) f (fun _ prev => W.heat prev)

theorem evolve_zero (f : List α → ℝ) : W.evolve f 0 = f := rfl

theorem evolve_succ (f : List α → ℝ) (t : ℕ) :
    W.evolve f (t+1) = W.heat (W.evolve f t) := rfl

theorem evolve_symm {f : List α → ℝ} (hf : Symmetric f) (t : ℕ) :
    Symmetric (W.evolve f t) := by
  induction t with
  | zero => exact hf
  | succ _ ih => exact W.heat_symm ih

theorem evolve_mean {n : ℕ} (hn : n < r) (f : List α → ℝ) (t : ℕ) :
    W.mean (n+1) (W.evolve f t) = W.mean (n+1) f := by
  induction t with
  | zero => rfl
  | succ t ih => exact (W.stationary hn _).trans ih

theorem mixing {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) (h0 : W.mean (n+1) f = 0) (t : ℕ) :
    W.normSq (n+1) (W.evolve f t) ≤
      (1 - 1/((n : ℝ)+1))^(2*t) * W.normSq (n+1) f := by
  induction t with
  | zero => simp [evolve_zero]
  | succ t ih =>
    rw [evolve_succ, Nat.mul_succ, add_comm (2*t), pow_add, mul_assoc]
    exact (W.contract hn hc hh (W.evolve_symm hf t) ((W.evolve_mean hn f t).trans h0)).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem mixing_dot {n : ℕ} (hn : n < r) (hc : W.Connected) (hh : W.Hessian)
    {f : List α → ℝ} (hf : Symmetric f) (h0 : W.mean (n+1) f = 0)
    (g : List α → ℝ) (t : ℕ) :
    W.dot (n+1) g (W.evolve f t) ^ 2 ≤
      W.normSq (n+1) g * ((1 - 1/((n : ℝ)+1))^(2*t) * W.normSq (n+1) f) :=
  (W.cauchy _ _ _).trans (mul_le_mul_of_nonneg_left
    (W.mixing hn hc hh hf h0 t) (W.norm_nn _ _))

end Law
end LorentzianMatroidExpansion.Walk
