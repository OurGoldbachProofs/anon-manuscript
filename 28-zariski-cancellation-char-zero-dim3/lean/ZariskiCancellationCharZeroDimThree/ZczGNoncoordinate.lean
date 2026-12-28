import Mathlib.Algebra.MvPolynomial.Eval
import ZariskiCancellationCharZeroDimThree.ZczGSection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {p s : ℕ} [CharP k p] [Fact p.Prime]

/-- The obstruction persists for every substitution for z and t in a polynomial ring
of arbitrary cardinality. In particular adjoining additional variables cannot help. -/
theorem gupta_no_variable {σ : Type*} (hs : 1 < s) (hps : ¬p ∣ s)
    (z t : MvPolynomial σ k) (i : σ) :
    z ^ (p ^ 2) + t + t ^ (s * p) ≠ MvPolynomial.X i := by
  intro he
  let f : MvPolynomial σ k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval (fun _ => Polynomial.X)
  have h := congrArg f he
  rw [map_add, map_add, map_pow, map_pow,
    show f (MvPolynomial.X i) = Polynomial.X from MvPolynomial.aeval_X _ _] at h
  exact gupta_no_section hs hps (f z) (f t) h

/-- No ambient polynomial automorphism carries the line polynomial to a coordinate. -/
theorem gupta_not_stably_coordinate {σ : Type*} (hs : 1 < s) (hps : ¬p ∣ s)
    (z t : MvPolynomial σ k) (F : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (i : σ) :
    F (z ^ (p ^ 2) + t + t ^ (s * p)) ≠ MvPolynomial.X i := by
  rw [map_add, map_add, map_pow, map_pow]
  exact gupta_no_variable hs hps _ _ _

end ZariskiCancellationCharZeroDimThree
