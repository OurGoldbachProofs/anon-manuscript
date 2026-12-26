import ModularTorus.Sparse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace ModularTorus
open Finset
open scoped Classical

variable {G Q S : Type} [CommGroup G] [Fintype G] [CommGroup Q] [Fintype Q] [Fintype S]

theorem complete_second (x : S → G) :
    ∑ χ : Dual G, ‖wave x χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ c, (load x c : ℝ) ^ 2 := by
  simp_rw [regroup]
  exact parseval _

theorem complete_fourth (x : S → G) :
    ∑ χ : Dual G, ‖wave x χ‖ ^ 4 = (Fintype.card G : ℝ) * mulEnergy x := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Dual G)), zeroWave, Complex.norm_natCast,
    fourth_moment]

/-- All characters including the principal one that factor through the quotient. -/
def quotientSpectrum (f : G →* Q) : Finset (Dual G) := univ.image (liftChar f)

theorem residual_moment (x : S → G) (f : G →* Q) (hf : Function.Surjective f) (j : ℕ) :
    ∑ χ ∈ univ \ quotientSpectrum f, ‖wave x χ‖ ^ j =
      (∑ χ : Dual G, ‖wave x χ‖ ^ j) - ∑ χ : Dual Q, ‖wave (f ∘ x) χ‖ ^ j := by
  rw [sum_sdiff_eq_sub (subset_univ _), quotientSpectrum, sum_image (liftInj f hf).injOn]
  rfl

/-- Removing an entire quotient spectrum before the peak estimate
retains its exact fourth moment, including any small quotient spikes. -/
theorem residual_bound (x : S → G) (hx : Function.Injective x) (f : G →* Q)
    (hf : Function.Surjective f) (A : ℝ)
    (h : ∀ χ ∉ quotientSpectrum f, ‖wave x χ‖ ^ 2 ≤ A) :
    (Fintype.card G : ℝ) * mulEnergy x - (Fintype.card Q : ℝ) * mulEnergy (f ∘ x) ≤
      A * ((Fintype.card G : ℝ) * Fintype.card S -
        (Fintype.card Q : ℝ) * ∑ c, (load (f ∘ x) c : ℝ) ^ 2) := by
  have h₂ := residual_moment x f hf 2
  rw [complete_second (f ∘ x), ← add_sum_erase _ _ (mem_univ (0 : Dual G)),
    zeroWave, Complex.norm_natCast, fullMoment x hx] at h₂
  have h₄ := residual_moment x f hf 4
  rw [complete_fourth, complete_fourth] at h₄
  rw [← h₄]
  have he : (Fintype.card G : ℝ) * Fintype.card S =
      (Fintype.card S : ℝ) ^ 2 + (Fintype.card S : ℝ) *
        ((Fintype.card G : ℝ) - Fintype.card S) := by ring
  rw [he, ← h₂, mul_sum]
  apply sum_le_sum
  intro χ hc
  rw [show 4 = 2 + 2 by rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (h _ (mem_sdiff.mp hc).2) (sq_nonneg _)

end ModularTorus
