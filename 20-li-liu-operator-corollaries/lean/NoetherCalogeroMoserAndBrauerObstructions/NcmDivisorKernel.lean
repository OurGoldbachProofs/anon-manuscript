import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisor
import NoetherCalogeroMoserAndBrauerObstructions.NcmFAction
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open MvPolynomial
open scoped Classical
variable {L : Type*} [Field L] {n : ℕ}

def divisors (x : ratField L n) := fractionDiv (MvPolynomial (Fin n) L) x

theorem divisors_mul {x y : ratField L n} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisors (x*y) = divisors x + divisors y := fractionDiv_mul _ hx hy

theorem divisors_one : divisors (1 : ratField L n) = 0 := by
  have p := divisors_mul (x := (1 : ratField L n)) one_ne_zero one_ne_zero
  rwa [one_mul, left_eq_add] at p

theorem divisors_zero_iff {x : ratField L n} (hx : x ≠ 0) :
    divisors x = 0 ↔ ∃ a : L, x = algebraMap L _ a := by
  let A := MvPolynomial (Fin n) L
  constructor
  · obtain ⟨p,q,hp,hq,rfl⟩ := fraction_presentation A hx
    rw [divisors, fractionDiv_spec A hp hq, sub_eq_zero, polynomialDiv_associated hp hq]
    intro h
    obtain ⟨u,hu⟩ := h.symm
    obtain ⟨a,_,e⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have hn := (map_ne_zero_iff _ (IsFractionRing.injective A (ratField L n))).mpr hq
    refine ⟨a, ?_⟩
    rw [← hu, e, map_mul, mul_div_cancel_left₀ _ hn, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · rintro ⟨a,rfl⟩
    have ha : a ≠ 0 := fun h => hx (by rw [h,map_zero])
    have hu := (isUnit_iff_ne_zero.mpr ha).map (algebraMap L A)
    rw [IsScalarTower.algebraMap_apply L A (ratField L n), divisors, fractionDiv_apply hu.ne_zero,
      polynomialDiv_unit hu]

theorem divisors_eq_iff {x y : ratField L n} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisors x = divisors y ↔ ∃ a : L, x = algebraMap L _ a * y := by
  have e := divisors_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at e
  rw [e, add_eq_right, divisors_zero_iff (div_ne_zero hx hy)]
  simp only [div_eq_iff hy]

end

end NoetherCalogeroMoserAndBrauerObstructions
