import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AxialPoisson
open Finset

-- A different constant row in every spherical harmonic block.
theorem anchored {ι : Type} (s : Finset ι) (L V Q : ι → ℝ) (D : ℝ)
    (h : ∀ j ∈ s, ∀ z : ℝ, 0 ≤ L j*z^2 + 2*z*V j + Q j)
    (hK : ∑ j ∈ s, Q j ≤ 2*D) :
    2*(∑ j ∈ s, V j) - D/36 ≤ 72*(∑ j ∈ s, L j) := by
  have ht : 0 ≤ ∑ j ∈ s, (L j*(-72)^2 + 2*(-72)*V j + Q j) :=
    sum_nonneg (fun i hi => h i hi (-72))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at ht
  linarith

-- Positive charges certify a lower count, negative ones an upper count.
theorem levy (z count : ℝ) (n : ℕ)
    (h : (n=70 ∧ z ≤ 0 ∧ count ≤ 70) ∨ (n=74 ∧ 0 ≤ z ∧ 74 ≤ count) ∨
      (n=72 ∧ count=72)) : n*z ≤ count*z := by
  rcases h with ⟨rfl, hz, hc⟩ | ⟨rfl,hz,hc⟩ | ⟨rfl,rfl⟩ <;>
    norm_num <;> nlinarith

-- The union of the two punctured lattices can be used as the index type.
theorem transfer {ι : Type} (f g z v : ι → ℝ) (E P Q Z V L : ℝ)
    (hf : HasSum f (6*E/Real.pi^4 - 3/4)) (hg : HasSum g (Q-P))
    (hz : HasSum z Z) (hv : HasSum v V)
    (cost : ∀ i, v i ≤ f i - g i + z i) (bound : Z ≤ 72*L) :
    Real.pi^4/6*(3/4+Q-P+V-72*L) ≤ E := by
  have h := hasSum_le cost hv ((hf.sub hg).add hz)
  have ht : 3/4+Q-P+V-72*L ≤ 6*E/Real.pi^4 := by linarith
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [ht]

-- A polynomial quotient giving the Gaussian quadrature remainder exactly.
theorem stieltjes (x z p a : ℝ) (hx : 0 < x) (hz : 0 ≤ z) (ha : a ≠ 0) :
    (a^2-p^2)/((x+z)*a^2) ≤ 1/(x+z) := by
  have h : 0 < a^2 := sq_pos_of_ne_zero ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ x+z by linarith)]

theorem dualUpper (x a b : ℝ) (hx : 0 < x) (h : x*a+b ≤ 1) :
    a ≤ (1-b)/x := by
  rw [le_div_iff₀ hx]; linarith

-- If the first shell can only be even, the two exclusion certificates give 72.
theorem shellCount (n : ℕ) (h : Even n) (lo : ¬ n ≤ 70) (hi : ¬ 74 ≤ n) :
    n=72 := by
  obtain ⟨k,hk⟩ := h
  omega

end AxialPoisson

#print axioms AxialPoisson.anchored
#print axioms AxialPoisson.levy
#print axioms AxialPoisson.transfer
#print axioms AxialPoisson.stieltjes
#print axioms AxialPoisson.dualUpper
#print axioms AxialPoisson.shellCount
