import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MarkerShift

/-- The inner row can move with the outer frequency. -/
theorem shiftedRows {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (u : ι → ℝ) (v : ι → κ → ℝ) (A B : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (ha : ∑ i ∈ s, u i ≤ A)
    (hb : ∀ i ∈ s, ∑ j ∈ t, v i j ≤ B) (hn : 0 ≤ B) :
    ∑ i ∈ s, ∑ j ∈ t, u i * v i j ≤ A * B := by
  calc
    _ ≤ ∑ i ∈ s, u i * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb i hi) (hu i hi)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hn

theorem oneSlot (g R h b : ℝ) (hg : 0 < g) (hs : g ≤ R)
    (hb : R*h ≤ b) :
    g/R*(1+R^2/g*h) ≤ 1+b := by
  have hr : 0 < R := hg.trans_le hs
  have hx : g/R*(1+R^2/g*h) = g/R+R*h := by field_simp
  rw [hx]
  exact add_le_add (by rw [div_le_iff₀ hr]; simpa using hs) hb

theorem bothSlots (g k R h b : ℝ) (hg : 0 < g) (hk : 0 < k)
    (hs : g ≤ R) (ht : k ≤ R) (hh : 0 ≤ h) (hb : R*h ≤ b) :
    g/R*(1+R^2/g*h)*(k/R*(1+R^2/k*h)) ≤ (1+b)^2 := by
  have hr := hg.trans_le hs
  have hn : 0 ≤ b := (mul_nonneg hr.le hh).trans hb
  rw [sq (1+b)]
  exact mul_le_mul (oneSlot g R h b hg hs hb)
    (oneSlot k R h b hk ht hb) (by positivity) (by positivity)

theorem offDiagonal (t b d f : ℝ) (hd : d = 1/2-t)
    (hh : f ≤ b+t) (ht : t ≤ 99960/1000000) (hb : b ≤ 2/100000) :
    2*f+2*b-d/2 ≤ -(1/50000) := by linarith

theorem margin (t : ℝ) (ht : t < 1/10) :
    ∃ b : ℝ, 0 < b ∧ 5*t/2+4*b-1/4 < 0 := by
  exact ⟨(1-10*t)/32, by linarith, by linarith⟩

theorem centeredFactor (test principal : ℝ) :
    (test-principal)+principal = test := sub_add_cancel _ _

theorem zeroMode (a b : ℝ) :
    a*b - a*b - a*b + a*b = 0 := by ring

theorem divisorBudget (l d e : ℝ) (hl : l ≥ 4/100000)
    (hd : d ≤ 2/100000) (he : e ≤ 5/1000000) :
    d+e-l ≤ -(15/1000000) := by linarith

end MarkerShift

#print axioms MarkerShift.shiftedRows
#print axioms MarkerShift.oneSlot
#print axioms MarkerShift.bothSlots
#print axioms MarkerShift.offDiagonal
#print axioms MarkerShift.margin
#print axioms MarkerShift.centeredFactor
#print axioms MarkerShift.zeroMode
#print axioms MarkerShift.divisorBudget
