module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Polynomial
open scoped ComplexConjugate

noncomputable def traceFive : ℂ[X] :=
  X^5 + X^4 - C 5 * X^3 - C 5 * X^2 + C 4 * X + C 3

def traceValue (x : ℝ) : ℝ := x^5 + x^4 - 5*x^3 - 5*x^2 + 4*x + 3

noncomputable def salemTen : ℤ[X] := X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1

lemma trace_eval (x : ℝ) : traceFive.eval (x:ℂ) = ↑(traceValue x) := by
  simp [traceFive, traceValue]

lemma accumulate_linear {P A : ℂ[X]} {x : ℂ} (ha : A ∣ P)
    (hz : P.eval x = 0) (hn : A.eval x ≠ 0) : A * (X-C x) ∣ P := by
  obtain ⟨B,rfl⟩ := ha
  rw [eval_mul] at hz
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (Or.resolve_left (mul_eq_zero.mp hz) hn))

set_option maxHeartbeats 1000000 in
lemma trace_factor {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (ha : traceValue a = 0) (hb : traceValue b = 0) (hc : traceValue c = 0)
    (hd : traceValue d = 0) (he : traceValue e = 0) :
    traceFive = (X-C (a:ℂ))*(X-C (b:ℂ))*(X-C (c:ℂ))*(X-C (d:ℂ))*(X-C (e:ℂ)) := by
  have h (x : ℝ) (hx : traceValue x = 0) : traceFive.eval (x:ℂ) = 0 := by
    rw [trace_eval, hx, Complex.ofReal_zero]
  have A := dvd_iff_isRoot.mpr (show traceFive.IsRoot (a:ℂ) from h a ha)
  have B := accumulate_linear A (h b hb) (by simp [sub_eq_zero, hab.ne'])
  have Cc := accumulate_linear B (h c hc)
    (by simp [sub_eq_zero, hbc.ne', (hab.trans hbc).ne'])
  have D := accumulate_linear Cc (h d hd)
    (by simp [sub_eq_zero, hcd.ne', (hbc.trans hcd).ne', (hab.trans (hbc.trans hcd)).ne'])
  have E := accumulate_linear D (h e he)
    (by simp [sub_eq_zero, hde.ne', (hcd.trans hde).ne', (hbc.trans (hcd.trans hde)).ne',
       (hab.trans (hbc.trans (hcd.trans hde))).ne'])
  apply eq_of_monic_of_dvd_of_natDegree_le _ _ E
  · unfold traceFive
    compute_degree!
    apply le_of_eq
    symm
    compute_degree!
  · monicity!
  · unfold traceFive
    monicity!

noncomputable def quad (a : ℝ) : ℂ[X] := X^2 - C (a:ℂ) * X + 1

lemma trace_lift {a b c d e : ℝ}
    (hf : traceFive = (X-C (a:ℂ))*(X-C (b:ℂ))*(X-C (c:ℂ))*(X-C (d:ℂ))*(X-C (e:ℂ))) :
    salemTen.map (algebraMap ℤ ℂ) = quad a * quad b * quad c * quad d * quad e := by
  apply Polynomial.funext
  intro x
  by_cases hx : x = 0
  · simp [hx, salemTen, quad]
  have H (y : ℝ) : (quad y).eval x =
      x * (X - C (y:ℂ)).eval (x+x⁻¹) := by
    simp only [quad, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    field_simp
    ring
  have J : (salemTen.map (algebraMap ℤ ℂ)).eval x = x^5 * traceFive.eval (x+x⁻¹) := by
    simp [salemTen, traceFive]
    field_simp
    ring
  rw [J,hf]
  simp only [eval_mul,H]
  ring

#print axioms trace_eval
#print axioms accumulate_linear
#print axioms trace_factor
#print axioms trace_lift

end EffectiveRothLehmerAndPisot
