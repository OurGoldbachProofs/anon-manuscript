import ZariskiCancellationCharZeroDimThree.ZczDRegular
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem dual_curve (f : A →ₗ[k] k) (p : Polynomial A) :
    ∃ q : Polynomial k, ∀ r : k, q.eval r = f (p.eval (algebraMap k A r)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s+t,fun r => by rw [Polynomial.eval_add, hs, ht, Polynomial.eval_add, map_add]⟩
  | monomial n b =>
    refine ⟨Polynomial.monomial n (f b), fun r => ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, ← map_pow, mul_comm b,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A polynomial family over a possibly nonreduced algebra cannot agree
with a nonzero pure pole on the punctured line. -/
theorem pole_zero [CharZero k] {a : A} {n : ℕ}
    {p : Polynomial A} (he : ∀ r : kˣ,
    algebraMap k A (r:k) ^ (n+1) * p.eval (algebraMap k A (r:k)) = a) : a = 0 := by
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hn
  obtain ⟨q,hq⟩ := dual_curve f p
  have h : Polynomial.X ^ (n+1) * q = Polynomial.C (f a) := by
    apply Danielewski.scalar_ext (k := k)
    intro r
    rw [show Danielewski.scalar k r = (r:k) from rfl,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hq, Polynomial.eval_C,
      ← smul_eq_mul, ← map_smul, Algebra.smul_def, map_pow, he]
  have h0 := congrArg (Polynomial.eval (0 : k)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.succ_ne_zero _), zero_mul, Polynomial.eval_C] at h0
  exact hf h0.symm

end

end ZariskiCancellationCharZeroDimThree.Rees
