import AlgebraicLifting.Projective.FacetGeometry

/-! # Initial forms by evaluation on the projective boundary -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K]

def boundary (w : ι → ℤ) (b : ℤ) (x : ι → K) (k : Unit ⊕ ι) : K :=
  if weight w k = b then affinePoint x k else 0

def faceRows [Fintype ι] (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K) (w : ι → ℤ) :=
  fun i => initialForm (P i) w (f i)

def completion [Fintype ι] (d : ι → ℕ) (f : ι → MvPolynomial ι K) :=
  fun i => complete (d i) (f i)

variable {w : ι → ℤ} {b : ℤ} {x : ι → K}

theorem boundary_has_zero (hw : w ≠ 0) (b : ℤ) (x : ι → K) :
    ∃ j, boundary w b x j = 0 := by
  by_cases h : b = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    refine ⟨.inr i,?_⟩
    simp [boundary, weight, h, show w i ≠ 0 from hi]
  exact ⟨.inl (),by simp [boundary, weight, Ne.symm h]⟩

theorem boundary_nonzero (hb : IsMinimum w b) (hx : ∀ i, x i ≠ 0) :
    ∃ j, boundary w b x j ≠ 0 := by
  obtain ⟨k,hk⟩ := hb.2
  refine ⟨k,?_⟩
  rw [boundary, ite_eq_left hk]
  cases k with
  | inl j => exact one_ne_zero
  | inr i => exact hx i

variable [Fintype ι] [DecidableEq ι] {P : MixedVolume.Poly ι} {d : ℕ} {p : MvPolynomial ι K}

open scoped Classical in
theorem boundary_monomial (hP : P.body = (d : ℝ) • unitSimplex ι)
    (hb : IsMinimum w b) (x : ι → K) {e : ι →₀ ℕ} (he : embed e ∈ P.body) (c : K) :
    eval (boundary w b x) (monomial (completeExponent d e) c) =
      if embed e ∈ lowerFace P w then eval x (monomial e c) else 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  split
  next hm =>
    have hs := (simplex_face hP hb he).mp hm
    have hv : (∏ k, boundary w b x k ^ completeExponent d e k) =
        ∏ k, affinePoint x k ^ completeExponent d e k := by
      apply prod_congr rfl
      intro k _
      by_cases hk : completeExponent d e k = 0
      · rw [hk,pow_zero,pow_zero]
      rw [boundary, ite_eq_left (hs k hk)]
    rw [hv, Fintype.prod_sum_type, Fintype.prod_unique, eval_monomial,
      Finsupp.prod_fintype _ _ (by simp)]
    simp [affinePoint, exponent_right]
  next hm =>
    rw [simplex_face hP hb he] at hm
    push Not at hm
    obtain ⟨k,hk,hk'⟩ := hm
    rw [prod_eq_zero (mem_univ k) (by rw [boundary, ite_eq_right hk', zero_pow hk]), mul_zero]

theorem eval_initialForm (hP : P.body = (d : ℝ) • unitSimplex ι)
    (hp : p ∈ MixedVolume.slice K P.body) (hb : IsMinimum w b) (x : ι → K) :
    eval x (initialForm P w p) = eval (boundary w b x) (complete d p) := by
  classical
  rw [complete, initialForm, map_sum, map_sum, sum_filter]
  apply sum_congr rfl
  intro e he
  simpa only [apply_ite (eval x), map_zero] using
    (boundary_monomial hP hb x (mem_slice.mp hp e he) (p.coeff e)).symm

/-- The opposite facet is the restriction to the hyperplane at infinity. -/
theorem eval_at_infinity [Nonempty ι] (hP : P.body = (d : ℝ) • unitSimplex ι)
    (hp : p ∈ MixedVolume.slice K P.body) (x : ι → K) :
    eval x (initialForm P (fun _ => -1) p) =
      eval (Sum.elim (fun _ : Unit => 0) x) (complete d p) := by
  have hb : IsMinimum (fun _ : ι => -1) (-1) := by
    refine ⟨?_,.inr (Classical.arbitrary ι),rfl⟩
    rintro (j|i) <;> simp [weight]
  rw [eval_initialForm hP hp hb]
  have he : boundary (fun _ : ι => -1) (-1) x = Sum.elim (fun _ : Unit => 0) x := by
    funext j
    cases j <;> simp [boundary,weight,affinePoint]
  rw [he]

end Facet

end AlgebraicLifting.Projective
