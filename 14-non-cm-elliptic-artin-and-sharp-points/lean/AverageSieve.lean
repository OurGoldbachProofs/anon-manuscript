import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace AverageSieve

-- Twice the mean weight, degree cost and orbit exponent, indexed from one.
def u : Fin 5 → ℤ := ![0,2,4,5,6]
def cost : Fin 5 → ℤ := ![0,3,5,6,6]
def orb : Fin 5 → ℤ := ![0,1-1,0,2,5]

theorem accounts (j : Fin 5) (hj : j ≠ 0) :
    let v : ℤ := j.val
    let w := v*(v-1)/2
    cost j = v*(4-v)+w ∧ w + orb j - v^2 - 2 = -u j - 1 ∧
      cost j - 1 ≤ u j ∧ cost j + 1 ≤ 2*u j ∧ cost j + 1 ≤ 4*v := by
  fin_cases j <;> norm_num [u,orb,cost] at *

theorem steps (i : Fin 4) :
    u i.succ ≤ u i.castSucc + 2 ∧ 2 ≤ u i.succ := by
  fin_cases i <;> norm_num [u]

theorem overflow (a b q T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ T)
    (hab : a*b ≤ T*q) (hd : (a^2 ≤ T ∧ b ≤ T) ∨ a*q ≤ T) :
    a^4*b^2 ≤ T^4 := by
  have h : a^2*b ≤ T^2 := by
    rcases hd with ⟨h₁,h₂⟩ | h
    · rw [sq T]
      exact mul_le_mul h₁ h₂ hb ht
    calc
      _ = a*(a*b) := by ring
      _ ≤ a*(T*q) := mul_le_mul_of_nonneg_left hab ha
      _ = T*(a*q) := by ring
      _ ≤ T*T := mul_le_mul_of_nonneg_left h ht
      _ = T^2 := by ring
  calc
    _ = (a^2*b)^2 := by ring
    _ ≤ (T^2)^2 := by gcongr
    _ = T^4 := by ring

-- A row (x,y) killing [I₂;U] cannot have zero tail unless the row vanishes.
theorem rowKernel {K ι : Type} [Field K] [Fintype ι]
    (U : ι → Fin 2 → K) (x : Fin 2 → K) (y : ι → K)
    (hz : ∀ j, x j + ∑ i, y i * U i j = 0) (hy : y = 0) : x = 0 := by
  funext j
  simpa [hy] using hz j

theorem injectiveTail {K ι : Type} [Field K] [Fintype ι]
    (U : ι → Fin 2 → K) (L : Submodule K ((Fin 2 → K) × (ι → K)))
    (hz : ∀ a ∈ L, ∀ j, a.1 j + ∑ i, a.2 i * U i j = 0) :
    Function.Injective (fun v : L => v.val.2) := by
  intro v w h
  have ht : (v.val - w.val).2 = 0 := sub_eq_zero.mpr h
  have hx := rowKernel U _ _ (hz _ (L.sub_mem v.property w.property)) ht
  exact Subtype.ext (sub_eq_zero.mp (Prod.ext hx ht))

theorem twoColumns (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    q^2 ≤ q^(2*d) :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem rates : (1:ℚ)/2 + 4/12 = 5/6 ∧ (1:ℚ)-2/12 = 5/6 ∧
    (1:ℚ)-4/24 = 5/6 ∧ (1:ℚ)-6/28 = 11/14 := by norm_num

end AverageSieve

#print axioms AverageSieve.accounts
#print axioms AverageSieve.steps
#print axioms AverageSieve.overflow
#print axioms AverageSieve.rowKernel
#print axioms AverageSieve.injectiveTail
#print axioms AverageSieve.twoColumns
#print axioms AverageSieve.rates
