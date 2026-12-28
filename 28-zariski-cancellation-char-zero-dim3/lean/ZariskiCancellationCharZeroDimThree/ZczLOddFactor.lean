import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {A : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]

/-- A single simple prime factor forbids a rational square. The descent
uses no unique factorization or algebraic closure. -/
theorem simple_prime_nonsquare {p t : A} (hp : Prime p) (ht : ¬ p ∣ t) (x y : A)
    (hy : y ≠ 0) : x ^ 2 + y ^ 2 * (p * t) ≠ 0 := by
  induction y using (wellFounded_dvdNotUnit (α := A)).induction generalizing x with
  | h y ih =>
    intro he
    have hpx : p ∣ x ^ 2 := by
      refine ⟨-(y ^ 2 * t), ?_⟩
      exact (add_eq_zero_iff_eq_neg.mp he).trans (by ring)
    obtain ⟨u, rfl⟩ := hp.dvd_of_dvd_pow hpx
    have hrel : p * u ^ 2 + y ^ 2 * t = 0 := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [mul_zero]
      exact Eq.trans (by ring) he
    have hpy : p ∣ y ^ 2 * t := by
      refine ⟨-(u ^ 2), ?_⟩
      exact (add_eq_zero_iff_neg_eq.mp hrel).symm.trans (by ring)
    obtain ⟨v, rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hpy).resolve_right ht)
    have hv := right_ne_zero_of_mul hy
    apply ih v ⟨hv, p, hp.not_isUnit, mul_comm p v⟩ u hv
    apply mul_left_cancel₀ hp.ne_zero
    rw [mul_zero]
    exact Eq.trans (by ring) hrel

theorem simple_prime_cube_anisotropic {p t b : A} (hp : Prime p) (ht : ¬ p ∣ t)
    (hb : b = p * t) (x y : A) (hy : y ≠ 0) : x ^ 2 + y ^ 2 * b ^ 3 ≠ 0 := by
  have hn : b ≠ 0 := hb ▸ mul_ne_zero hp.ne_zero (fun h => ht (h ▸ dvd_zero _))
  intro he
  apply simple_prime_nonsquare hp ht x (y * b) (mul_ne_zero hy hn)
  rw [← hb]
  exact Eq.trans (by ring) he

end ZariskiCancellationCharZeroDimThree
