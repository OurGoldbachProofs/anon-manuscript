import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000

namespace MixedDiagonalGuard
theorem cubeClasses (t : ℕ) : t^3%9 ∈ [0,1,8] := by
  have h : ∀ j : Fin 9, j.val^3%9 ∈ [0,1,8] := by decide +kernel
  rw [Nat.pow_mod]
  exact h ⟨t%9,Nat.mod_lt _ (by decide)⟩

theorem sixthClasses (t : ℕ) : t^6%9 ∈ [0,1] := by
  have h : ∀ j : Fin 9, j.val^6%9 ∈ [0,1] := by decide +kernel
  rw [Nat.pow_mod]
  exact h ⟨t%9,Nat.mod_lt _ (by decide)⟩

/-- The stronger modulus nine already eliminates all primitive sign patterns. -/
theorem sixSix (x y z : ℕ) (h : x^3%9 ≠ 0 ∨ y^6%9 ≠ 0 ∨ z^6%9 ≠ 0) :
    (x^3+5*y^6+11*z^6)%9 ≠ 0 ∧ (x^3+5*y^6)%9 ≠ 11*z^6%9 ∧
    (x^3+11*z^6)%9 ≠ 5*y^6%9 ∧ x^3%9 ≠ (5*y^6+11*z^6)%9 := by
  have hx := cubeClasses x
  have hy := sixthClasses y
  have hz := sixthClasses z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz
  omega

theorem largerExponent : 51^3 + 5*7^6 = (11:ℕ)*2^16 ∧
    (51:ℕ).Coprime 7 ∧ (51:ℕ).Coprime 2 ∧ (7:ℕ).Coprime 2 := by decide +kernel

theorem positiveQuartics :
    17^4 + 2^6*3*7*5^4 = (31:ℕ)^4 ∧
    3^7 + 5^5 = (83:ℕ)*2^6 ∧ 7^4 + 3^6*31 = (2:ℕ)^3*5^5 ∧
    1+2^4 = (17:ℕ) ∧ 1+31 = (2:ℕ)^5 := by decide +kernel

#print axioms cubeClasses
#print axioms sixthClasses
#print axioms sixSix
#print axioms largerExponent
#print axioms positiveQuartics
end MixedDiagonalGuard
