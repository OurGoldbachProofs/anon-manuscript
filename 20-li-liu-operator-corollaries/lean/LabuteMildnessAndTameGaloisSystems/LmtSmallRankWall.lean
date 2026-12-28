import Mathlib.Tactic.NormNum
import LabuteMildnessAndTameGaloisSystems.LmtHilbertSeries
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def QuadraticDimensions (d : ℕ) (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ a 1 = d ∧ (∀ i, 0 ≤ a i) ∧
    ∀ n, a (n+2) = d * a (n+1) - d * a n

theorem two_generators (a : ℕ → ℤ) (h : QuadraticDimensions 2 a) : False := by
  obtain ⟨x,y,z,w⟩ := h
  have f := z 4
  have a0 := w 0
  have a1 := w 1
  have a2 := w 2
  norm_num at *
  omega

theorem three_generators (a : ℕ → ℤ) (h : QuadraticDimensions 3 a) : False := by
  obtain ⟨x,y,z,w⟩ := h
  have f := z 6
  have a0 := w 0
  have a1 := w 1
  have a2 := w 2
  have a3 := w 3
  have a4 := w 4
  norm_num at *
  omega

end LabuteMildnessAndTameGaloisSystems

end
