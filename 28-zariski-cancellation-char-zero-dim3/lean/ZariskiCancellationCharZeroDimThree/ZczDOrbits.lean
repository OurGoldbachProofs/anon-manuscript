import ZariskiCancellationCharZeroDimThree.ZczDShears
import Mathlib.RingTheory.LocalRing.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- The two unit charts obtained by translating once in the two possible
directions, together with the original chart, cover every local point. -/
theorem exists_shear_unit [IsLocalRing R] {c a b d : R} (hc : 2*c = 1)
    (h : a*b = d^2 - 1) : ∃ t : R, IsUnit (a + 2*d*t + b*t^2) := by
  by_cases ha : IsUnit a
  · exact ⟨0, by simpa using ha⟩
  have hd : IsUnit d := by
    have e : d*d + -(a*b) = 1 := by linear_combination -h
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with hd | hab
    · exact isUnit_of_mul_isUnit_left hd
    · have hab' : IsUnit (a*b) := by simpa using hab.neg
      exact False.elim (ha (isUnit_of_mul_isUnit_left hab'))
  have two := IsUnit.of_mul_eq_one c hc
  have hu : IsUnit ((a+2*d*1+b*1^2) + -(a+2*d*(-1)+b*(-1)^2)) := by
    rw [show (a+2*d*1+b*1^2) + -(a+2*d*(-1)+b*(-1)^2) = 2*(2*d) by ring]
    exact two.mul (two.mul hd)
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h1 | h2
  · exact ⟨1, h1⟩
  · exact ⟨-1, by simpa using h2.neg⟩

def pole (k : Type) [CommRing k] : A₁ k →ₐ[k] k := point 0 0 1 (by simp)

theorem at_pole (f : A₁ k →ₐ[k] R)
    (hx : f (x k) = 0) (hy : f (y k) = 0) (hz : f (z k) = 1) :
    f = (Algebra.ofId k R).comp (pole k) := by
  apply quadric_ext <;> simp only [pole, AlgHom.comp_apply, point_x, point_y, point_z,
    map_zero, map_one, hx, hy, hz]

theorem shear_to_axis (f : A₁ k →ₐ[k] R) (hu : IsUnit (f (x k))) :
    ∃ t : R, expPoint (shearX k) f t (z k) = 1 ∧ expPoint (shearX k) f t (y k) = 0 := by
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  let t := b*(1-f (z k))
  have hz : expPoint (shearX k) f t (z k) = 1 := by
    rw [shearX_z]
    unfold t
    rw [← mul_assoc, hb, one_mul, add_sub_cancel]
  refine ⟨t, hz, hu.mul_left_cancel ?_⟩
  have h := quadric_map (expPoint (shearX k) f t)
  rw [shearX_x, hz, one_pow, sub_self] at h
  rw [h, mul_zero]

theorem shear_to_pole {c : R} (hc : 2*c = 1) (f : A₁ k →ₐ[k] R)
    (hz : f (z k) = 1) (hy : f (y k) = 0) :
    expPoint (shearY k) f (-c * f (x k)) = (Algebra.ofId k R).comp (pole k) := by
  apply at_pole
  · rw [shearY_x, hy, hz]
    linear_combination -f (x k)*hc
  · rw [shearY_y, hy]
  · rw [shearY_z, hz, hy, zero_mul, add_zero]

end ZariskiCancellationCharZeroDimThree.Danielewski
