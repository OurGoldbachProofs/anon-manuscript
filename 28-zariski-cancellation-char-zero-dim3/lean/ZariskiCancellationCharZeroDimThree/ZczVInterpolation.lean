import ZariskiCancellationCharZeroDimThree.ZczVGeneric
import ZariskiCancellationCharZeroDimThree.ZczTInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- A single cleared polynomial represents all nonzero scalar fibers as well
as the generic value. The exponent can depend on the element. -/
def Interpolates (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) (a : R k) : Prop :=
  ∃ (n : ℕ) (p : Polynomial F),
    (∀ u : kˣ, p.eval (algebraMap k F (u : k)) = (algebraMap k F (u : k))^n *
      genericPoint i hi (atUnit k u a)) ∧
    p.eval (i (P k)) = i (P k)^n * i a

theorem interpolate_add {i : R k →ₐ[k] F} {hi : i (P k) ≠ 0} {a b : R k}
    (ha : Interpolates i hi a) (hb : Interpolates i hi b) : Interpolates i hi (a+b) := by
  obtain ⟨m,p,hp,h₁⟩ := ha
  obtain ⟨n,q,hq,h₂⟩ := hb
  refine ⟨m+n, Polynomial.X^n*p + Polynomial.X^m*q, fun u => ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, hp, hq, map_add, pow_add]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, h₁, h₂, map_add, pow_add]
    ring

theorem interpolate_mul {i : R k →ₐ[k] F} {hi : i (P k) ≠ 0} {a b : R k}
    (ha : Interpolates i hi a) (hb : Interpolates i hi b) : Interpolates i hi (a*b) := by
  obtain ⟨m,p,hp,h₁⟩ := ha
  obtain ⟨n,q,hq,h₂⟩ := hb
  refine ⟨m+n, p*q, fun u => ?_, ?_⟩
  · simp only [Polynomial.eval_mul, hp, hq, map_mul, pow_add]
    ring
  · simp only [Polynomial.eval_mul, h₁, h₂, map_mul, pow_add]
    ring

theorem interpolate_all (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) (a : R k) :
    Interpolates i hi a := by
  refine inductionR k (Interpolates i hi) ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ => interpolate_add) (fun _ _ => interpolate_mul) a
  · intro c
    exact ⟨0, Polynomial.C (algebraMap k F c), fun u => by simp, by simp⟩
  · exact ⟨0, Polynomial.X, fun u => by simp, by simp⟩
  · refine ⟨1, Polynomial.C (i (P k) * i (X k)), fun u => ?_, ?_⟩
    · rw [Polynomial.eval_C, pow_one, atUnit_X, map_mul, AlgHom.commutes, generic_X,
        ← mul_assoc, parameter_inv, one_mul]
    · rw [Polynomial.eval_C, pow_one]
  · exact ⟨0, Polynomial.C (i (Y k)), fun u => by simp [generic_Y], by simp⟩
  · refine ⟨0, Polynomial.X^2 * Polynomial.C (i (Z k) / i (P k)^2), fun u => ?_, ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        pow_zero, one_mul, atUnit_Z, map_mul, map_pow, AlgHom.commutes, generic_Z]
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        pow_zero, one_mul, mul_div_cancel₀ _ (pow_ne_zero _ hi)]
  · exact ⟨0, Polynomial.C (i (T k)), fun u => by simp [generic_T], by simp⟩

end ZariskiCancellationCharZeroDimThree.Rees
