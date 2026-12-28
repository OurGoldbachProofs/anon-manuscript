import CaccettaHaggkvistFlagAlgebraSystems.ChcMonotone
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

/-! Five-position linear and quadratic tests as functionals on a law.
The six block constructors correspond to the six three-root types. -/

inductive Combination (p q : ℤ) : (Dist → ℤ) → Prop where
  | entry (a b c d e f g h i j : Mark) :
      Combination p q (fun w => w a b c d e f g h i j)
  | surplus (a b e c f h : Mark) :
      Combination p q (fun w => test w a b e c f h (degree p q))
  | three (e c f h : Mark) : Combination p q
      (fun w => test w .back .back e c f h (fun d g i _ => supply p q d g i i))
  | four (e f h : Mark) :
      Combination p q (fun w => test w .back .back e .back f h (supply p q))
  | type0 (v : Vector) : Combination p q (fun w => quadratic (block w .blank .blank .blank) v)
  | type1 (v : Vector) : Combination p q (fun w => quadratic (block w .blank .blank .arrow) v)
  | type4 (v : Vector) : Combination p q (fun w => quadratic (block w .blank .arrow .arrow) v)
  | type5 (v : Vector) : Combination p q (fun w => quadratic (block w .blank .arrow .back) v)
  | type8 (v : Vector) : Combination p q (fun w => quadratic (block w .blank .back .back) v)
  | type13 (v : Vector) : Combination p q (fun w => quadratic (block w .arrow .arrow .arrow) v)
  | add {f g} : Combination p q f → Combination p q g →
      Combination p q (fun w => f w + g w)
  | scale (m : ℕ) {f} : Combination p q f → Combination p q (fun w => (m : ℤ) * f w)

def Separates (p q : ℤ) : Prop :=
  ∃ f, Combination p q f ∧ ∀ w, (∀ a b e, supportedAt w a b e) →
    (∀ a b e, symmetricAt w a b e) → 0 < mass w → f w < 0

variable {p q : ℤ}

theorem degree_mono (hq : 0 < q) (hle : p * 12500000 ≤ 4280427 * q)
    (a b e : Mark) : degreeAt sample p q a b e := by
  intro c f h
  refine Four.cross_nonneg hq (by decide : (0 : ℤ) < 12500000) (degree_all a b e c f h) ?_
  unfold test degree
  exact Four.sum3_cross fun d => Four.sum3_cross fun g =>
    Four.sum3_cross fun i => Four.sum3_cross fun j =>
      Four.degree_cross hle (support_all a b e c d f g h i j).1 _

theorem three_mono (hq : 0 < q) (hle : p * 12500000 ≤ 4280427 * q) :
    induction3 sample p q := by
  intro e c f h
  refine Four.cross_nonneg hq (by decide : (0 : ℤ) < 12500000) (inductionThree e c f h) ?_
  unfold test supply
  exact Four.sum3_cross fun d => Four.sum3_cross fun g =>
    Four.sum3_cross fun i => Four.sum3_cross fun j =>
      Four.supply_cross hle (support_all .back .back e c d f g h i j).1 _ _

theorem four_mono (hq : 0 < q) (hle : p * 12500000 ≤ 4280427 * q) :
    induction4 sample p q := by
  intro e f h
  refine Four.cross_nonneg hq (by decide : (0 : ℤ) < 12500000) (inductionFour e f h) ?_
  unfold test supply
  exact Four.sum3_cross fun d => Four.sum3_cross fun g =>
    Four.sum3_cross fun i => Four.sum3_cross fun j =>
      Four.supply_cross hle (support_all .back .back e .back d f g h i j).1 _ _

theorem combination_nonnegative (hq : 0 < q) (hle : p * 12500000 ≤ 4280427 * q)
    {f : Dist → ℤ} (hf : Combination p q f) : 0 ≤ f sample := by
  induction hf with
  | entry a b c d e f g h i j => exact (support_all a b e c d f g h i j).1
  | surplus a b e c f h => exact degree_mono hq hle a b e c f h
  | three e c f h => exact three_mono hq hle e c f h
  | four e f h => exact four_mono hq hle e f h
  | type0 v => exact psd0 v
  | type1 v => exact psd1 v
  | type4 v => exact psd4 v
  | type5 v => exact psd5 v
  | type8 v => exact psd8 v
  | type13 v => exact psd13 v
  | add _ _ ih ik => exact add_nonneg ih ik
  | scale m _ ih => exact mul_nonneg (Int.natCast_nonneg m) ih

theorem no_separator (hq : 0 < q) (hle : p * 12500000 ≤ 4280427 * q) :
    ¬ Separates p q := by
  rintro ⟨_,hf,hn⟩
  exact (not_lt_of_ge (combination_nonnegative hq hle hf))
    (hn sample support_all symmetry_all (normalized.symm ▸ exact_sample.1))

theorem grid_lower (hp : p < 342435) : ¬ Separates p 1000000 :=
  no_separator (by decide) (by omega)

end Chc.Lower
