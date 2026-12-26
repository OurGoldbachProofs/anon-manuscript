import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ContinuationWindows

/-- A new prime slot is the smallest one. An earlier subset has size c. -/
def usable (a b s g c w : ℝ) : Prop :=
  c+w < b ∧ (a < c+w ∨ (s < c+w ∧ g < c+2*w))

theorem first_pair {a b s g l d w D : ℝ} (h₁ : l < D-s)
    (h₂ : 2*d < b) (h₃ : g < 2*(D-l)-d)
    (h₄ : D ≤ l+d+w) (h₅ : w ≤ d) : usable a b s g d w := by
  exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

noncomputable def start (a s g c : ℝ) : ℝ := min (a-c) (max (s-c) ((g-c)/2))

theorem segment {a b s g c w : ℝ} (h : start a s g c < w) (k : w < b-c) :
    usable a b s g c w := by
  refine ⟨by linarith, ?_⟩
  unfold start at h
  rcases lt_or_ge (a-c) w with h₁ | h₁
  · left
    linarith
  · right
    have h₂ : max (s-c) ((g-c)/2) < w := by
      by_contra! h₃
      exact (not_le.mpr h) (le_min h₁ h₃)
    constructor <;> linarith [le_max_left (s-c) ((g-c)/2), le_max_right (s-c) ((g-c)/2)]

theorem join {a b s g c d l u w : ℝ}
    (h₁ : start a s g c < l) (h₂ : start a s g d < b-c)
    (h₃ : u < b-d) (h₄ : l ≤ w) (h₅ : w ≤ u) :
    usable a b s g c w ∨ usable a b s g d w := by
  rcases lt_or_ge w (b-c) with h | h
  · exact Or.inl (segment (h₁.trans_le h₄) h)
  · exact Or.inr (segment (h₂.trans_le h) (h₅.trans_lt h₃))

theorem robust {a b s g c x y w : ℝ} (hl : x ≤ c) (hu : c ≤ y)
    (h₁ : start a s g x < w) (h₂ : w < b-y) : usable a b s g c w := by
  obtain ⟨_, h | ⟨h, k⟩⟩ := segment (b := b) h₁ (by linarith)
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

end ContinuationWindows

#print axioms ContinuationWindows.first_pair
#print axioms ContinuationWindows.segment
#print axioms ContinuationWindows.join
#print axioms ContinuationWindows.robust
