import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! An additive subgroup of signs containing each isolated bit is the full space. -/
variable {I : Type*} [Fintype I] [DecidableEq I]

def toggle (i j : I) : ZMod 2 := if j=i then 1 else 0

theorem coordinates_sum (v : I → ZMod 2) :
    ∑ i, (fun j => v i * toggle i j) = v := by
  funext j
  simp [Finset.sum_apply,toggle]

theorem all_signs (S : AddSubgroup (I → ZMod 2)) (hs : ∀ i, toggle i ∈ S)
    (v : I → ZMod 2) : v ∈ S := by
  rw [← coordinates_sum v]
  apply S.sum_mem
  intro i _
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h|h
  · simp only [h,zero_mul]
    exact S.zero_mem
  · simp only [h,one_mul]
    exact hs i

end SolvableDescentAndGrunwaldSystems
