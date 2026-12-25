import TwistCompatibility.Genus2.Curves.CurveD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TwistCompatibility.Genus2.Curves.CurveD

theorem normalization : (2:ℚ)*96*50*49*48*2 = 6720^2 := by norm_num

def denominators : List ℤ := [96,50,49,48,2]

theorem roots_shift : model.roots.map (96 - ·) = denominators := by decide

def quintic (d x : ℚ) : ℚ :=
  model.lead * d * (model.roots.map fun a => x - (a : ℚ)).prod

def sextic (d u : ℚ) : ℚ :=
  d * u * (denominators.map fun n => u + 1 / (n : ℚ)).prod

theorem substitution (d u : ℚ) (hu : u ≠ 0) :
    quintic d (96 + 1/u) * (u^3 / 6720)^2 = sextic d u := by
  norm_num [quintic,sextic,denominators,model]
  field_simp
  ring

theorem change_equation (d u y : ℚ) (hu : u ≠ 0) :
    y^2 = quintic d (96 + 1/u) ↔ (y * u^3 / 6720)^2 = sextic d u := by
  rw [← substitution d u hu, mul_div_assoc, mul_pow]
  exact (mul_left_inj' (by exact pow_ne_zero 2 (div_ne_zero (pow_ne_zero 3 hu)
    (by norm_num : (6720:ℚ) ≠ 0)))).symm

abbrev QuinticChart (d : ℚ) :=
  {P : ℚ × ℚ // P.1 ≠ 96 ∧ P.2^2 = quintic d P.1}

abbrev SexticChart (d : ℚ) :=
  {P : ℚ × ℚ // P.1 ≠ 0 ∧ P.2^2 = sextic d P.1}

theorem recover_x (x : ℚ) : 96 + 1 / (1 / (x - 96)) = x := by simp

theorem recover_u (u : ℚ) : 1 / (96 + 1/u - 96) = u := by simp

/-- Rational points on the two complementary affine charts are identified
with the same twist parameter. -/
def birational (d : ℚ) : QuinticChart d ≃ SexticChart d where
  toFun P := by
    let u := 1 / (P.val.1 - 96)
    have hu : u ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr P.property.1)
    refine ⟨(u, P.val.2 * u^3 / 6720),hu,(change_equation d u _ hu).mp ?_⟩
    rw [show 96 + 1/u = P.val.1 from recover_x _,P.property.2]
  invFun P := by
    have hu := P.property.1
    refine ⟨(96 + 1 / P.val.1, P.val.2 * 6720 / P.val.1^3),?_,?_⟩
    · exact ne_of_apply_ne (· - (96:ℚ)) (by simpa using one_div_ne_zero hu)
    · apply (change_equation d P.val.1 _ hu).mpr
      rw [show P.val.2 * 6720 / P.val.1^3 * P.val.1^3 / 6720 = P.val.2 by field_simp]
      exact P.property.2
  left_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · exact recover_x _
    · have hn := sub_ne_zero.mpr P.property.1
      dsimp only
      field_simp
  right_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · exact recover_u _
    · have hu := P.property.1
      dsimp only
      rw [recover_u]
      field_simp

end TwistCompatibility.Genus2.Curves.CurveD
