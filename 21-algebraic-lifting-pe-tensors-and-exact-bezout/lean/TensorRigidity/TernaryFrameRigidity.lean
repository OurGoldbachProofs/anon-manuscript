import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.TernaryFrameRigidity

open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The intersection with a second coordinate plane is the common axis. -/
theorem axis_intersection (D P : Submodule K V) (f : V →ₗ[K] K)
    (w x : V) (hw0 : f w = 0)
    (hx1 : f x = 1) (hp : P ≤ ker f)
    (hspan : ∀ y ∈ D, ∃ a b : K, y = a • x + b • w)
    (y : V) (hy : y ∈ D ⊓ P) : ∃ b : K, y = b • w := by
  obtain ⟨a,b,e⟩ := hspan y hy.1
  have h0 : f y = 0 := hp hy.2
  rw [e, map_add, map_smul, map_smul, hw0, hx1] at h0
  have ha : a = 0 := by simpa using h0
  exact ⟨b, by simpa [ha] using e⟩

/-- Comparing a pure coefficient and one mixed word fixes a shear. -/
theorem unique_shear (a b x y : K) (ha : a ≠ 0)
    (h : a = b) (he : a*x = b*y) : x = y := by
  rw [← h] at he
  exact mul_left_cancel₀ ha he

theorem pair_ratio (a b x y : K) (hb : b ≠ 0)
    (hx : a + b*x = 0) (hy : a + b*y = 0) : x = y := by
  exact mul_left_cancel₀ hb (add_left_cancel (hx.trans hy.symm))

/-- In a triple over the prime field of characteristic three the three
nonzero signs coincide as soon as their sum vanishes. -/
theorem signs (x y z : K)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (hs : x+y+z = 0) :
    x = y ∧ y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals
    first
    | exact ⟨rfl,rfl⟩
    | exfalso
      apply one_ne_zero (α := K)
      first | linear_combination hs | linear_combination -hs

theorem disjoint_triples (m k : ℕ) (hc : m ≤ 23 + k)
    (hp : 3*k ≤ m) : m ≤ 34 := by omega

theorem rank_three_direction (N f c : ℕ) (h : N ≤ 2*81 + f + c)
    (hf : f ≤ 34) (hc : c ≤ 15) : N ≤ 211 := by omega

theorem parallel_exclusion (N : ℕ) (h : N ≤ 81 + 2*(3*9 + 6*6)) :
    N < 212 := by omega

theorem rank_four_direction (f general pure dirs : ℕ)
    (hf : 50 ≤ f) (hg : f ≤ general + 9)
    (hp : pure ≤ 4 * 3 * 3) (hs : 3 * general ≤ 9 * dirs)
    (hframe : pure < general → dirs ≤ 13 ∨ dirs ≤ 6 + 1) : False := by
  have h : pure < general := by omega
  specialize hframe h
  omega

theorem third_ball (N : ℕ)
    (h : N ≤ 81 + 9*5 + 3 + 2 ∨ 4*N ≤ 121 + 242) : N ≤ 131 := by omega

end TensorRigidity.TernaryFrameRigidity
