import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open MvPolynomial
noncomputable section

def quarticForm (K : Type*) [Field K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 4 + X 1 ^ 4 - X 2 ^ 4

theorem quarticSmooth {K : Type*} [Field K] [CharZero K] (P : Fin 3 → K) (hp : P ≠ 0) :
    ∃ i, eval P (pderiv i (quarticForm K)) ≠ 0 := by
  by_contra! h
  apply hp
  funext i
  have hi := h i
  fin_cases i <;> norm_num [quarticForm,pderiv_pow,pderiv_X, Pi.single_apply] at hi ⊢
  all_goals exact hi

def quarticList : Finset (ℚ × ℚ) := {(1,0),(-1,0),(0,1),(0,-1)}

theorem fourthRoots {x : ℚ} : x^4 = 1 ↔ x = 1 ∨ x = -1 := by
  rw [show x^4 = (x^2)^2 by ring, show (1 : ℚ) = 1^2 by norm_num,
    sq_eq_sq_iff_eq_or_eq_neg]
  norm_num [show x^2 ≠ -1 by nlinarith]

theorem quarticAffine (x y : ℚ) : x^4 + y^4 = 1 ↔ (x,y) ∈ quarticList := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst x
      have hy : y^4 = 1 := by simpa using h
      simp [quarticList,fourthRoots.mp hy]
    by_cases hy : y = 0
    · subst y
      have ht : x^4 = 1 := by simpa using h
      simp [quarticList,hx,fourthRoots.mp ht]
    exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour)
      x y 1 hx hy one_ne_zero (by simpa)).elim
  · simp [quarticList]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

theorem quarticProjective (x y z : ℚ) (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x^4 + y^4 = z^4 ↔ z ≠ 0 ∧ (x/z,y/z) ∈ quarticList := by
  rw [← quarticAffine]
  by_cases hz : z = 0
  · subst z
    have hn : 0 < x^4 + y^4 := by
      rcases hp with h|h|h
      · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
      · contradiction
    simp [hn.ne']
  · simp only [hz,ne_eq,not_false_eq_true,true_and, div_pow, ← add_div, div_eq_iff (pow_ne_zero 4 hz),
      one_mul]

theorem quarticCount : quarticList.card = 4 := by decide

end

end Ufc
