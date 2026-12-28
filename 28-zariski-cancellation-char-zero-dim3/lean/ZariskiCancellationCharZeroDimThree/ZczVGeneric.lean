import ZariskiCancellationCharZeroDimThree.ZczVUnit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def cubicPoint (a b c d : F) (h : a^2 * c = b^2 + d^3 + a) : Cubic.Three k →ₐ[k] F :=
  Charts.atPoint (h := Cubic.eqn k) ![a,-c,b,d] ((Cubic.eval_zero k _).mpr (by
    change a^2 * (-c) + b^2 + d^3 + a = 0
    linear_combination -h))

theorem cubicPoint_X₀ (a b c d : F) (h : a^2 * c = b^2 + d^3 + a) :
    cubicPoint a b c d h (X₀ k) = a := by
  rw [X₀, cubicPoint, Charts.atPoint_coord]
  rfl

theorem cubicPoint_Y₀ (a b c d : F) (h : a^2 * c = b^2 + d^3 + a) :
    cubicPoint a b c d h (Y₀ k) = b := by
  rw [Y₀, cubicPoint, Charts.atPoint_coord]
  rfl

theorem cubicPoint_Z₀ (a b c d : F) (h : a^2 * c = b^2 + d^3 + a) :
    cubicPoint a b c d h (Z₀ k) = c := by
  rw [Z₀, cubicPoint, map_neg, Charts.atPoint_coord]
  exact neg_neg _

theorem cubicPoint_T₀ (a b c d : F) (h : a^2 * c = b^2 + d^3 + a) :
    cubicPoint a b c d h (T₀ k) = d := by
  rw [T₀, cubicPoint, Charts.atPoint_coord]
  rfl

theorem generic_relation (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) :
    (i (P k) * i (X k))^2 * (i (Z k) / i (P k)^2) =
      i (Y k)^2 + i (T k)^3 + i (P k) * i (X k) := by
  have he := congrArg i (relR k)
  simp only [map_mul, map_add, map_pow] at he
  rw [mul_pow, mul_comm (i (P k)^2), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hi), he]

def genericPoint (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) : Cubic.Three k →ₐ[k] F :=
  cubicPoint _ _ _ _ (generic_relation i hi)

theorem generic_X (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) :
    genericPoint i hi (X₀ k) = i (P k) * i (X k) :=
  cubicPoint_X₀ _ _ _ _ (generic_relation i hi)

theorem generic_Y (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) :
    genericPoint i hi (Y₀ k) = i (Y k) :=
  cubicPoint_Y₀ _ _ _ _ (generic_relation i hi)

theorem generic_Z (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) :
    genericPoint i hi (Z₀ k) = i (Z k) / i (P k)^2 :=
  cubicPoint_Z₀ _ _ _ _ (generic_relation i hi)

theorem generic_T (i : R k →ₐ[k] F) (hi : i (P k) ≠ 0) :
    genericPoint i hi (T₀ k) = i (T k) :=
  cubicPoint_T₀ _ _ _ _ (generic_relation i hi)

end ZariskiCancellationCharZeroDimThree.Rees
