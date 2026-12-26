import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ThreePhaseWindows

theorem twoResidues (d n : ℕ) (hd : 2 ≤ d) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n*a ≤ b ∧ n*b ≤ d*a ∧
      b < d*a ∧ a < d*b) ↔ n^2 ≤ d := by
  constructor
  · rintro ⟨a,b,ha,_,h₁,h₂,_⟩
    apply le_of_mul_le_mul_right _ ha
    rw [pow_two, mul_assoc]
    exact (Nat.mul_le_mul_left _ h₁).trans h₂
  · intro h
    by_cases hn : n = 0
    · subst n
      exact ⟨1,1,by decide,by decide,by simp,by simp,by simpa,by simpa⟩
    · have hnd : n < d := by nlinarith
      refine ⟨1,n,by decide,by omega,by simp,?_,by simpa,?_⟩
      · simpa [pow_two] using h
      · have hx := Nat.mul_le_mul hd (show 1 ≤ n by omega)
        omega

theorem shortCycle (a b x y d : ℕ) (hx : 0 < x)
    (h : a*y ≤ d*x) (g : b*x ≤ y) : a*b ≤ d := by
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ g).trans h

theorem longCycle (a b c x y z d : ℕ) (hx : 0 < x)
    (h : a*y ≤ d*x) (g : b*z ≤ y) (k : c*x ≤ z) :
    a*b*c ≤ d := by
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc, mul_assoc]
  exact (Nat.mul_le_mul_left a ((Nat.mul_le_mul_left b k).trans g)).trans h

theorem reverseCycle (a b c x y z d : ℕ) (hx : 0 < x)
    (h : a*y ≤ d*x) (g : b*z ≤ d*y) (k : c*x ≤ z) :
    a*b*c ≤ d^2 := by
  apply le_of_mul_le_mul_right _ hx
  calc
    _ = a*(b*(c*x)) := by ring
    _ ≤ a*(d*y) := Nat.mul_le_mul_left a ((Nat.mul_le_mul_left b k).trans g)
    _ = d*(a*y) := by ring
    _ ≤ d*(d*x) := Nat.mul_le_mul_left d h
    _ = _ := by ring

theorem expandedCycle (d n k : ℕ) (h : d < n) (hk : 0 < k) :
    d^k < n^k := Nat.pow_lt_pow_left h (by omega)

theorem mixedExample : (3:ℕ)*2 > 5 ∧ (3:ℕ)^3 > 5^2 ∧ (2:ℕ)^3 > 7 ∧
    (2:ℕ)^2 > 3 ∧ (2:ℕ)^3 = 8 := by decide +kernel

#print axioms twoResidues
#print axioms shortCycle
#print axioms longCycle
#print axioms reverseCycle
#print axioms expandedCycle
#print axioms mixedExample
end ThreePhaseWindows
