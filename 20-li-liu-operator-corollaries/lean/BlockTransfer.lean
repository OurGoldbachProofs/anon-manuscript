import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BlockTransfer

theorem phaseProjection (x y s t : ℝ) :
    (x*s+y*t)^2+(x*t-y*s)^2 = (x^2+y^2)*(s^2+t^2) := by ring

theorem symmetricDifferences (x y a b p : ℝ) :
    ((x+a)*(y+b)-p)+((x-a)*(y-b)-p)-2*(x*y-p) = 2*a*b := by ring

theorem blockEnergy (x y z w : ℝ) :
    (x+y-2*z)^2+(w-z)^2 ≤ 8*(x^2+y^2+z^2+w^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x+z),sq_nonneg (y+z),sq_nonneg (w+z),
    sq_nonneg x, sq_nonneg y, sq_nonneg w]

theorem centredSecond {α : Type*} [Fintype α] (f : α → ℝ)
    (m : ℝ) (h : ∑ i, f i = Fintype.card α*m) :
    ∑ i, (f i-m)^2 = ∑ i, f i^2 - Fintype.card α*m^2 := by
  simp_rw [show ∀ i, (f i-m)^2 = f i^2-f i*(2*m)+m^2 by intro i; ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,h]
  simp
  ring

theorem exponentChoice (r : ℝ) (h : 0 < r) (h' : r < 1) :
    2 < 4-2*r ∧ 4-2*r < 4 ∧ (4-(4-2*r))/2=r := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem constantObstruction (p q c : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : 11 ≤ 7+c*p*q^2) : 4/(p*q^2) ≤ c := by
  rw [div_le_iff₀ (by positivity : 0 < p*q^2)]
  linarith

end BlockTransfer

#print axioms BlockTransfer.phaseProjection
#print axioms BlockTransfer.symmetricDifferences
#print axioms BlockTransfer.blockEnergy
#print axioms BlockTransfer.centredSecond
#print axioms BlockTransfer.exponentChoice
#print axioms BlockTransfer.constantObstruction
