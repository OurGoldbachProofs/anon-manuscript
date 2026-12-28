import CaccettaHaggkvistFlagAlgebraSystems.ChcMonotone
import CaccettaHaggkvistFlagAlgebraSystems.ChcObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Four

/-! A separating functional must be negative on every exchangeable law
of full admissible support. Any strictly negative orbit table meets this
necessary condition. Integer combinations allow common denominators. -/

inductive Combination (p q : ℤ) : (Dist → ℤ) → Prop where
  | entry (a b c d e f : Mark) : Combination p q (fun w => w a b c d e f)
  | degree (a b d : Mark) : Combination p q (fun w => regularity w p q a b d)
  | common (d : Mark) : Combination p q (fun w => induction3 w p q d)
  | tangent (a b : ℕ) : Combination p q (fun w =>
      edgeGap w * ((b : ℤ) * q) ^ 2 + 2 * (a : ℤ) * b * edgeSurplus w p q +
        (a : ℤ) ^ 2 * edgeMass w)
  | arrow (v : Vector) : Combination p q (fun w => quadratic (block w .arrow) v)
  | blank (v : Vector) : Combination p q (fun w => quadratic (block w .blank) v)
  | add {f g} : Combination p q f → Combination p q g →
      Combination p q (fun w => f w + g w)
  | scale (m : ℕ) {f} : Combination p q f → Combination p q (fun w => (m : ℤ) * f w)

def Separates (p q : ℤ) : Prop :=
  ∃ f, Combination p q f ∧ ∀ w, supported w → symmetric w → 0 < weight w → f w < 0

variable {p q : ℤ}

theorem degree_mono (hq : 0 < q) (hle : p * 400000 ≤ 138419 * q) (a b d : Mark) :
    0 ≤ regularity sample p q a b d := by
  refine cross_nonneg hq (by decide : (0 : ℤ) < 400000) (equalities a b d).ge ?_
  unfold regularity
  exact sum3_cross fun c => sum3_cross fun e => sum3_cross fun f =>
    degree_cross hle (full_support a b c d e f).1 _

theorem induction_mono (hq : 0 < q) (hle : p * 400000 ≤ 138419 * q) (d : Mark) :
    0 ≤ induction3 sample p q d := by
  refine cross_nonneg hq (by decide : (0 : ℤ) < 400000) (induction_slacks d) ?_
  unfold induction3
  exact sum3_cross fun c => sum3_cross fun e => sum3_cross fun f =>
    supply_cross hle (full_support .back .back c d e f).1 _ _

theorem tangent_mono (hle : p * 400000 ≤ 138419 * q) (a b : ℕ) :
    0 ≤ edgeGap sample * ((b : ℤ) * q) ^ 2 + 2 * (a : ℤ) * b * edgeSurplus sample p q +
      (a : ℤ) ^ 2 * edgeMass sample := by
  refine transfer_tangent arrow_mass determinant (by decide) ?_
    (Int.natCast_nonneg a) (Int.natCast_nonneg b)
  unfold edgeSurplus edgeMoment
  exact sum3_cross fun i => sum3_cross fun j => sum3_cross fun d =>
    sum3_cross fun e => sum3_cross fun f =>
      surplus_cross hle (full_support .arrow i j d e f).1 _ _

theorem combination_nonnegative (hq : 0 < q) (hle : p * 400000 ≤ 138419 * q)
    {f : Dist → ℤ} (hf : Combination p q f) : 0 ≤ f sample := by
  induction hf with
  | entry a b c d e f => exact (full_support a b c d e f).1
  | degree a b d => exact degree_mono hq hle a b d
  | common d => exact induction_mono hq hle d
  | tangent a b => exact tangent_mono hle a b
  | arrow v => exact psdArrow v
  | blank v => exact psdBlank v
  | add _ _ ih ik => exact add_nonneg ih ik
  | scale m _ ih => exact mul_nonneg (Int.natCast_nonneg m) ih

theorem no_separator (hq : 0 < q) (hle : p * 400000 ≤ 138419 * q) :
    ¬ Separates p q := by
  rintro ⟨_,hf,hn⟩
  exact (not_lt_of_ge (combination_nonnegative hq hle hf))
    (hn sample full_support exchange (normalize.symm ▸ exact_sample.1))

theorem grid_lower (hp : p < 346048) : ¬ Separates p 1000000 :=
  no_separator (by decide) (by omega)

end Chc.Four
