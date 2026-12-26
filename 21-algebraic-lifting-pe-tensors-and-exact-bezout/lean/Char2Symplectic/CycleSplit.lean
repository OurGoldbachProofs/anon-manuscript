import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Polynomial
variable {K : Type} [Field K]

/-- The substitution at one site is faithful on the part with one
or more rows leaving that site. -/
theorem splitTail (n : ℕ) (a b : K[X]) (ha : a.natDegree < n)
    (h : a + X^n * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    ext m
    have eq := congrArg (fun p : K[X] => p.coeff (m+n)) h
    change (a + X^n * b).coeff (m+n) = _ at eq
    rwa [coeff_add, coeff_eq_zero_of_natDegree_lt (show a.natDegree < m+n by omega),
      coeff_X_pow_mul, zero_add] at eq
  rw [hb, mul_zero, add_zero] at h
  exact ⟨h,hb⟩

/-- A two-parameter coefficient identity for the separated determinant.
The two brackets in the product are the two single-site lifted determinants. -/
theorem mixedDiscriminant {R : Type} [CommRing R] [CharP R 2]
    (a b h k x y u v : R) :
    let d := a*b*u + (a+x)*(b+y)*v
    let di := h*b*u + (h+1)*(b+y)*v
    let dj := a*k*u + (a+x)*(k+1)*v
    let dij := h*k*u + (h+1)*(k+1)*v
    di*dj + d*dij = (a+x*h)*(b+y*k)*u*v := by
  dsimp only
  ring_nf
  have h4 : (4 : R) = 0 := by rw [show (4:R) = 2+2 by norm_num,CharTwo.two_eq_zero,add_zero]
  simp only [h4, CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

/-- A loss of just one degree on one side and two on the other is
already enough to exclude a quadratic drop at the omitted vertex. -/
theorem cycleDegree {n : ℕ} {f g a b : K[X]} {u : K}
    (hu : u ≠ 0) (hf : f.natDegree = n) (hfn : f ≠ 0) (hg : g ≠ 0)
    (ha : a.natDegree < n) (hb : b.natDegree + 1 < n)
    (h : a*b = C u * f * g) : g.natDegree + 2 < n := by
  have hcn := C_ne_zero.mpr hu
  have eq := congrArg natDegree h
  rw [natDegree_mul (mul_ne_zero hcn hfn) hg, natDegree_mul hcn hfn, natDegree_C, hf] at eq
  have := natDegree_mul_le (p := a) (q := b)
  omega

/-- The exact four-step split of the two degrees in dimension eight. -/
theorem octicDegrees {f g a b : K[X]} {u : K}
    (hu : u ≠ 0) (hf : f.natDegree = 8) (hg : g.natDegree = 4)
    (ha : a.natDegree < 8) (hb : b.natDegree + 1 < 8)
    (h : a*b = C u * f * g) :
    (a.natDegree = 7 ∧ b.natDegree = 5) ∨
    (a.natDegree = 6 ∧ b.natDegree = 6) := by
  have fn : f ≠ 0 := by intro he; simp [he] at hf
  have gn : g ≠ 0 := by intro he; simp [he] at hg
  have cn := C_ne_zero.mpr hu
  have hh := mul_ne_zero (mul_ne_zero cn fn) gn
  rw [← h] at hh
  have eq := congrArg natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh),
    natDegree_mul (mul_ne_zero cn fn) gn, natDegree_mul cn fn, natDegree_C, hf,hg] at eq
  omega

theorem octicDrop {e a b : K} (he : e ≠ 0)
    (g : K[X]) (eq : g = C (e^4+a) * X^4 + C (e^2*a) * X^2 + C b) :
    g.natDegree = 4 ∨ (e^4 + a = 0 ∧ g.natDegree = 2) := by
  by_cases h : e^4+a = 0
  · have ha : a ≠ 0 := fun hz => pow_ne_zero 4 he (by simpa [hz] using h)
    right
    refine ⟨h,?_⟩
    rw [eq,h,map_zero,zero_mul,zero_add]
    have d : (C (e^2*a) * X^2).natDegree = 2 := by
      rw [natDegree_C_mul (mul_ne_zero (pow_ne_zero _ he) ha),natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [d, natDegree_C]; decide),d]
  left
  rw [eq,add_assoc]
  have d : (C (e^4+a) * X^4).natDegree = 4 := by
    rw [natDegree_C_mul h,natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt,d]
  rw [d]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [natDegree_C]
  refine max_lt ?_ (by decide)
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_C,natDegree_X_pow]
  decide

theorem quarticCycle {e b u : K} (he : e ≠ 0) (hu : u ≠ 0)
    (f a d : K[X]) (hf : f.natDegree = 4)
    (ha : a.natDegree < 4) (hd : d.natDegree + 1 < 4) :
    a*d ≠ C u * f * (C (e^2)*X^2+C b) := by
  intro h
  have h₁ : (C (e^2) * X^2).natDegree = 2 := by
    rw [natDegree_C_mul (pow_ne_zero _ he),natDegree_X_pow]
  have h₂ : (C (e^2)*X^2+C b).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h₁,natDegree_C]; decide), h₁]
  have fn : f ≠ 0 := by intro he; simp [he] at hf
  have gn : C (e^2)*X^2+C b ≠ 0 := by intro hn; rw [hn,natDegree_zero] at h₂; contradiction
  have := cycleDegree hu hf fn gn ha hd h
  omega

end Char2Symplectic.Network
