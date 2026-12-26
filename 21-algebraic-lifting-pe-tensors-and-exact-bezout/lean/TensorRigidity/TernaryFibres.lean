import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.TernaryFibres

variable {K : Type} [Field K]

/-- Orthogonality at the two zeros of a linear pencil. -/
theorem mixed_zero (a b x y : K) (h : a ≠ b) (ha : x + a*y = 0)
    (hb : x + b*y = 0) : x = 0 ∧ y = 0 := by
  have hz : (a-b)*y = 0 := by linear_combination ha - hb
  have hy := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
  exact ⟨by simpa [hy] using ha, hy⟩

/-- A contraction which takes values on one axis can be compared in two bases. -/
theorem shared_axis {E : Type} [AddCommGroup E] [Module K E]
    (f g : E →ₗ[K] E) (b : E) (h : f b = g b)
    (A B L : Submodule K E) (hf : f b ∈ A) (hg : g b ∈ B)
    (hi : A ⊓ B ≤ L) : f b ∈ L := by
  exact hi (show f b ∈ A ⊓ B from ⟨hf, h.symm ▸ hg⟩)

theorem unique_line {X : Type} (f : X → X) (a b c : X)
    (hab : f a = b) (hac : f a = c) : b = c := hab.symm.trans hac

/-- Every repeated nonzero direction costs either one pure contraction or
two non-pure contractions. -/
theorem repeated (pure pair single : ℕ) (hp : pure ≤ 4)
    (hs : single ≤ pure) (hc : 2 * pair + pure ≤ 13) :
    pair + single ≤ 8 := by omega

theorem rank_three_offset (N exceptional : ℕ) (he : exceptional ≤ 8)
    (hc : N ≤ 2 + 26 + 2 * exceptional) : N ≤ 44 := by omega

theorem rank_two_offset (N : ℕ) (hc : N ≤ 3 * 9 + 18) : N ≤ 45 := hc

theorem rank_two_direction (N full : ℕ) (h : N ≤ 2*81 + full)
    (hc : full ≤ 49 ∨ full ≤ 45 ∨ full ≤ 44) : N ≤ 211 := by omega

/-- In a ternary pencil with a diagonal direction on a three-space, the
normalized coefficients on that space must be a permutation. -/
theorem permutation_difference (x y z : K)
    (h : ∀ a : K, a = 0 ∨ a = 1 ∨ a = -1)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    x + y + z = 0 := by
  rcases h x with rfl | rfl | rfl <;>
    rcases h y with rfl | rfl | rfl <;>
    rcases h z with rfl | rfl | rfl <;> first | contradiction | ring

end TensorRigidity.TernaryFibres
