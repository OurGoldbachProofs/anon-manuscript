import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DivisorExclusion

/-- The multiplier of a retained pair on a primitive line has
logarithmic size d between the range forced by the population
and the range permitted by the whole lattice. -/
theorem necessary {r x u k m d g s : ℝ}
    (hp : 4*r-1-x ≤ m) (hd : m ≤ 2*d) (hk : 2*d ≤ k)
    (ha : r + 3*k/2 - m ≤ x+u) (hs : 1+x ≤ 4*s) (hf : x+u < g) :
    2*(r-s) ≤ d ∧ d < g-r := by
  constructor <;> linarith

theorem avoid {r x u k m g s : ℝ} {D : ℝ → Prop}
    (hp : 4*r-1-x ≤ m)
    (h : 0 < m → ∃ d, D d ∧ m ≤ 2*d ∧ 2*d ≤ k)
    (ha : r + 3*k/2 - m ≤ x+u) (hs : 1+x ≤ 4*s) (hr : s < r)
    (hD : ∀ d, D d → d < 2*(r-s) ∨ g-r ≤ d) :
    g ≤ x+u := by
  by_contra! hf
  obtain ⟨d,h₁,h₂,h₃⟩ := h (by linarith)
  obtain ⟨hl,hu⟩ := necessary hp h₂ h₃ ha hs hf
  rcases hD d h₁ with hj | hj <;> linarith

theorem coarse {r u x k m a g t : ℝ} (hr : a ≤ r) (hm : m ≤ k)
    (hp : 4*r-1-x ≤ m) (ht : x ≤ t)
    (ha : r+3*k/2-m ≤ x+u) (hg : 2*g ≤ 6*a-1-t) : g ≤ x+u := by
  linarith

theorem interval_test {r l d s g i h : ℝ} (hr : l ≤ r) (hd : i ≤ d)
    (hu : d ≤ i+h) (h₁ : 2*(r-s) ≤ d) (h₂ : d < g-r) :
    i ≤ g-l ∧ 2*(l-s) ≤ i+h := by
  constructor <;> linarith

theorem hb_cost {g : ℝ} (h : 13/42 ≤ g) :
    (5-g)/2 ≤ 197/84 ∧ (3-g)/4 ≤ 113/168 ∧ (113/168:ℝ) < 37/55 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem fi_cost {g x : ℝ} (hg : 473/1191 ≤ g) (hx : 311/1191 ≤ x) :
    (5-g)/4-17/32 < 57/92 ∧ (3-x)/2-3/4 < 57/92 := by
  constructor <;> linarith

end DivisorExclusion

#print axioms DivisorExclusion.necessary
#print axioms DivisorExclusion.avoid
#print axioms DivisorExclusion.coarse
#print axioms DivisorExclusion.interval_test
#print axioms DivisorExclusion.hb_cost
#print axioms DivisorExclusion.fi_cost
