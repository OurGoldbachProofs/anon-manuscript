import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CharacterBudget

theorem parsevalFibres {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → ℂ) (c : κ → ℂ) (d : ℂ)
    (hh : ∀ i j, ∑ b, A b i * star (A b j) = if i = j then d else 0)
    :
    ∑ b, (∑ i, A b i * c i) * star (∑ i, A b i * c i) =
      d * ∑ i, c i * star (c i) := by
  classical
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [show ∀ j b, A b j*c j*(star (c i)*star (A b i)) =
    A b j*star (A b i)*(c j*star (c i)) by intros; ring]
  simp_rw [← Finset.sum_mul, hh]
  simp

theorem productMoment {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (a b : ℝ) (ha : ∑ i ∈ s, (P i)^2 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, (Q i)^2 ≤ b) :
    ∑ i ∈ s, (P i * Q i)^2 ≤ a*b := by
  calc
    _ ≤ ∑ i ∈ s, (P i)^2*b := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)
    _ ≤ a*b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hb

theorem twoLevel {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (m z : ℝ) (hm : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, (v i)^2 ≤ m)
    (hz : ∑ i ∈ s, w i ≤ z) (h : 0 ≤ m) :
    ∑ i ∈ s, w i*(v i)^2 ≤ z*m := by
  calc
    _ ≤ ∑ i ∈ s, w i*m := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hv i hi) (hm i hi)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hz h

theorem sharpProjection (a b c : ℝ) (ha : 0 ≤ a)
    (he : a+b=6*c) (hc : c^2 ≤ a*b) : b ≤ 34*a := by
  by_contra! e
  nlinarith [congrArg (fun x : ℝ => x^2) he, mul_pos (sub_pos.mpr e) (show 0 < b by linarith)]

end CharacterBudget

#print axioms CharacterBudget.parsevalFibres
#print axioms CharacterBudget.productMoment
#print axioms CharacterBudget.twoLevel
#print axioms CharacterBudget.sharpProjection
