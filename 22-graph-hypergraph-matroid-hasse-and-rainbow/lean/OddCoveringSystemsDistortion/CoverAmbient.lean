import Mathlib
import OddCoveringSystemsDistortion.CoverProcess

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- The remaining factor R is not yet exposed. The full period is sizeQ t * R. -/
def ambientMass (L : List Class) (t : List Stage) (R n : ℕ) : ℚ :=
  pointMass L t (n % sizeQ t) / R

def ambientExp (L : List Class) (t : List Stage) (R : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ n ∈ Finset.range (sizeQ t * R), ambientMass L t R n * f n

variable {s : Stage} {t : List Stage} {R : ℕ}

theorem ambient_uniform (L : List Class) (Q n : ℕ) :
    ambientMass L [] Q n = 1 / (Q : ℚ) := by
  simp [ambientMass, pointMass]

theorem ambient_nonnegative (L : List Class) (hv : Valid t) (R n : ℕ) :
    0 ≤ ambientMass L t R n :=
  div_nonneg (pointMass_nonneg L hv _) (by positivity)

theorem ambient_periodic (L : List Class) (t : List Stage) (R n : ℕ) :
    ambientMass L t R (n % (sizeQ t * R)) = ambientMass L t R n := by
  rw [ambientMass, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), ambientMass]

theorem ambient_reweight (L : List Class) (s : Stage) (t : List Stage) (R n : ℕ) :
    ambientMass L (s :: t) R n =
      ambientMass L t (s.1 ^ s.2.1 * R) n *
        weight L s t (n % sizeQ t) ((n % sizeQ (s :: t)) / sizeQ t) := by
  rw [ambientMass, pointMass, ambientMass,
    Nat.mod_mod_of_dvd _ (show sizeQ t ∣ sizeQ (s :: t) from Nat.dvd_mul_right _ _),
    Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem ambient_marginal (L : List Class) (hv : Valid t) (hR : 0 < R) (f : ℕ → ℚ) :
    ambientExp L t R (fun n => f (n % sizeQ t)) = expect L t f := by
  rw [ambientExp, split_range (sizeQ_pos hv), expect]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  simp only [ambientMass, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hr : (R:ℚ) ≠ 0 := by positivity
  field_simp

theorem ambient_probability (L : List Class) (hv : Valid t) (hR : 0 < R) :
    ambientExp L t R (fun _ => 1) = 1 :=
  (ambient_marginal L hv hR (fun _ => 1)).trans (expect_total L hv)

theorem ambient_stage (L : List Class) (hv : Valid (s :: t)) (hR : 0 < R) :
    ambientExp L (s :: t) R (fun n => bitR (newBad L s t (n % sizeQ (s :: t)))) =
      expect L t (fun x => charge (alpha L s t x) s.2.2) :=
  (ambient_marginal L hv hR (fun n => bitR (newBad L s t n))).trans (stage_identity L hv)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.ambient_uniform
#print axioms OddCoveringSystemsDistortion.ambient_nonnegative
#print axioms OddCoveringSystemsDistortion.ambient_periodic
#print axioms OddCoveringSystemsDistortion.ambient_reweight
#print axioms OddCoveringSystemsDistortion.ambient_marginal
#print axioms OddCoveringSystemsDistortion.ambient_probability
#print axioms OddCoveringSystemsDistortion.ambient_stage
