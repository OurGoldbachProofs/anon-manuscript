import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
variable {σ : Type*} {ι : A →ₐ[k] MvPolynomial σ k}

/-- Degree zero is detected intrinsically inside any polynomial subalgebra. -/
theorem aeh_degree_zero_iff (hi : Function.Injective ι) (a : A) :
    (ι a).totalDegree = 0 ↔ ∃ c : k, a = algebraMap k A c := by
  constructor
  · intro h
    refine ⟨(ι a).coeff 0, hi ?_⟩
    rw [ι.commutes, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
  · rintro ⟨c, rfl⟩
    rw [ι.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]

/-- A nonzero parameter vanishing at a rational point has positive total degree. -/
theorem aeh_parameter_positive (hi : Function.Injective ι) (v : A →ₐ[k] k)
    {u : A} (hu : u ≠ 0) (hv : v u = 0) : 0 < (ι u).totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨c, rfl⟩ := (aeh_degree_zero_iff hi u).mp h
  rw [v.commutes, Algebra.algebraMap_self_apply] at hv
  exact hu (by rw [hv, map_zero])

/-- Removing a nonconstant factor after a constant shift strictly lowers degree. -/
theorem aeh_degree_drop (hi : Function.Injective ι) {a u b : A} {c : k}
    (hu : 0 < (ι u).totalDegree) (hb : b ≠ 0) (h : a - algebraMap k A c = u * b) :
    (ι b).totalDegree < (ι a).totalDegree := by
  have hu' : ι u ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.totalDegree_zero] at hu
    exact (lt_irrefl _) hu
  have hb' : ι b ≠ 0 := fun he => hb (hi (he.trans (map_zero ι).symm))
  have hd := MvPolynomial.totalDegree_sub_C_le (ι a) c
  rw [← MvPolynomial.algebraMap_eq, ← ι.commutes, ← map_sub, h, map_mul,
      MvPolynomial.totalDegree_mul_of_isDomain hu' hb'] at hd
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left hu) hd

end ZariskiCancellationCharZeroDimThree
