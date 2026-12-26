import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimitiveCollision

/-- The two exponents k and m measure the size of the full lattice box and
the number of retained pairs respectively. The latter can be smaller. -/
def collision (r x u k m : ℝ) : Prop :=
  0 ≤ m ∧ m ≤ k ∧ 4*r-1-x ≤ m ∧
    (k ≤ 6*r-2 ∨
      4-u ≤ 2*(2-2*r)+m+(2*r-k)+((2*r-k)/2+x) ∨
      4-u ≤ 2*(2-2*r)+m+((2*r-k)/2+min x u)+((2*r-k)/2+x) ∨
      1 ≤ 3*x+u)

/-- A primitive line with many retained multiples must also contain
many lattice points if every retained number has large prime factors. -/
theorem line_bound {r x u k m : ℝ} (hle : m ≤ k)
    (h : 4-u ≤ 2*(2-2*r)+m+(2*r-k)+((2*r-k)/2+x)) :
    r + k/2 ≤ x+u := by
  linarith

theorem height_bound {r x u k m : ℝ} (hle : m ≤ k)
    (h : 4-u ≤ 2*(2-2*r)+m+((2*r-k)/2+min x u)+((2*r-k)/2+x)) :
    4*r ≤ 3*(x+u) := by
  linarith [min_le_left x u, min_le_right x u]

theorem window {r x u k m t a g : ℝ} (h : collision r x u k m)
    (hx : x ≤ t) (hb : 2*r < 1-t) (hsmall : 3*g ≤ 4*r)
    (hrank : g + 2*t ≤ 1) (hreg : 2*g ≤ 6*a-1-t)
    (hw : a ≤ r ∨ (1+t < 4*r ∧ (0 < m → 2*(g-r) ≤ k))) :
    g ≤ x+u := by
  obtain ⟨_, hmk, hm, h₁ | h₂ | h₃ | h₄⟩ := h
  · linarith
  · have hline := line_bound hmk h₂
    rcases hw with ha | ⟨hf, hgap⟩
    · linarith
    · have := hgap (by linarith)
      linarith
  · linarith [height_bound hmk h₃]
  · linarith

theorem rough_window {r x u k m t a g d : ℝ} (h : collision r x u k m)
    (hx : x ≤ t) (hb : 2*r < 1-t) (hsmall : 3*g ≤ 4*r)
    (hrank : g+2*t ≤ 1) (hreg : 2*g ≤ 6*a-1-t)
    (hp : 1+t < 4*r) (hdiv : 0 < m → 2*d ≤ k)
    (hcredit : g ≤ r+d) : g ≤ x+u := by
  apply window h hx hb hsmall hrank hreg
  exact Or.inr ⟨hp, fun hm => by linarith [hdiv hm]⟩

end PrimitiveCollision

#print axioms PrimitiveCollision.line_bound
#print axioms PrimitiveCollision.height_bound
#print axioms PrimitiveCollision.window
#print axioms PrimitiveCollision.rough_window
