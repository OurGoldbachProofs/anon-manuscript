module
public import LorentzianMatroidExpansion.WalkDescent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

/-- Ordered face probabilities. Descending multiplicities are absorbed in
the choice of a uniform ordering. Inactive faces carry zero mass. -/
structure Law (α : Type*) [Fintype α] (r : ℕ) where
  w : List α → ℝ
  nn : ∀ s, 0 ≤ w s
  perm : ∀ {s t}, s.Perm t → w s = w t
  root : w [] = 1
  balance : ∀ s, s.length < r → ∑ x, w (x :: s) = w s

namespace Law
variable {r : ℕ} (W : Law α r)

def graph (s : List α) : Graph α where
  w x y := W.w (y :: x :: s)
  nn x y := W.nn (y :: x :: s)
  symm x y := W.perm (List.Perm.swap x y _)

theorem degree (s : List α) (hs : s.length + 2 ≤ r) (x : α) :
    (W.graph s).deg x = W.w (x :: s) :=
  W.balance (x :: s) (by simp; omega)

theorem mass (s : List α) (hs : s.length + 2 ≤ r) : (W.graph s).mass = W.w s := by
  simp only [Graph.mass, W.degree s hs, W.balance s (by omega)]

def links (s : List α) (hs : s.length + 3 ≤ r) : (W.graph s).Links where
  atVertex x := W.graph (x :: s)
  degree x y := W.degree (x :: s) (by simp; omega) y
  marginal y z := by
    change ∑ x, W.w (z :: y :: x :: s) = W.w (z :: y :: s)
    rw [← W.balance (z :: y :: s) (by simp; omega)]
    apply sum_congr rfl
    intro x _
    exact W.perm (((List.Perm.swap y x s).symm.cons z).trans (List.Perm.swap x z _))

def Connected : Prop :=
  ∀ s, s.length + 3 ≤ r → (W.graph s).Connected

def Top (a : ℝ) : Prop :=
  ∀ s, s.length + 2 = r → (W.graph s).Spectral a

theorem cascade (hc : W.Connected) {a : ℝ} (ht : W.Top a)
    (k : ℕ) (ha : ((k : ℝ) + 1) * a < 1) (s : List α) (hs : s.length + 2 + k = r) :
    (W.graph s).Spectral (a / (1 - k * a)) := by
  induction k generalizing s with
  | zero => simpa using ht s hs
  | succ k ih =>
    push_cast at ha
    have hl : ((k : ℝ) + 1) * a < 1 := by
      rcases le_total 0 a with h | h
      · linarith
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) zero_lt_one
    have hd : 0 < 1 - k * a := by
      rcases le_total 0 a with h | h
      · linarith
      · exact sub_pos.mpr (lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) zero_lt_one)
    have hf : a / (1 - k * a) < 1/2 := (div_lt_iff₀ hd).mpr (by linarith)
    have hk : a / (1 - k * a) / (1 - a / (1 - k * a)) =
        a / (1 - (↑(k+1 : ℕ) : ℝ) * a) := by
      push_cast
      rw [div_div, mul_sub, mul_div_cancel₀ a hd.ne']
      ring
    rw [← hk]
    exact (W.graph s).trickle (W.links s (by omega)) (hc s (by omega)) hf
      (fun x => ih hl (x :: s) (by simp; omega))

/-- The degree-two derivative test on the constant direction. -/
def Hessian : Prop :=
  ∀ s, s.length + 2 = r → ∀ f,
    (W.graph s).cross f f * (W.graph s).mass ≤ (W.graph s).total f ^ 2

theorem all_links (hc : W.Connected) (hh : W.Hessian)
    (s : List α) (hs : s.length + 2 ≤ r) : (W.graph s).Spectral 0 := by
  have ht : W.Top 0 := by
    intro t h f
    rcases (W.graph t).mass_nn.eq_or_lt with hz | hz
    · have hd := (sum_eq_zero_iff_of_nonneg
        (fun x _ => (W.graph t).deg_nn x)).mp hz.symm
      have h' (x : α) := hd x (mem_univ _)
      have hw (x y : α) := (W.graph t).row_zero (h' x) y
      simp [Graph.cross, Graph.total, hw, h']
    simpa using (le_div_iff₀ hz).mpr (hh t h f)
  simpa using W.cascade hc ht (r - (s.length + 2)) (by simp) s (by omega)

end Law
end LorentzianMatroidExpansion.Walk
