import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdGenerators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {H : Type*} [Group H] (a b : H)

theorem swapTwice {t x : H} (h : t*x=x⁻¹*t) : Commute (t^2) x := by
  have k := (show SemiconjBy t x x⁻¹ from h).inv_right
  rw [inv_inv] at k
  unfold Commute SemiconjBy
  rw [pow_two, mul_assoc, h, ← mul_assoc, k.eq, mul_assoc]

theorem translationRelations (u : b*a^2=(a^2)⁻¹*b) (v : a*b^2=(b^2)⁻¹*a) :
    Commute (a^2) (b^2) ∧ Commute (a^2) ((a*b)^2) ∧ Commute (b^2) ((a*b)^2) := by
  refine ⟨swapTwice v, (swapTwice ?_).symm, (swapTwice ?_).symm⟩
  · rw [mul_assoc, u, ← mul_assoc, (Commute.self_pow a 2).inv_right.eq, mul_assoc]
  · rw [mul_assoc, (Commute.self_pow b 2).eq, ← mul_assoc, v, mul_assoc]

theorem rewriteBA (u : b*a^2=(a^2)⁻¹*b) :
    b*a=(a^2)⁻¹*b^2*((a*b)^2)⁻¹*(a*b) := by
  apply mul_right_cancel (b := a*b)
  calc
    b*a*(a*b) = b*a^2*b := by simp only [pow_two, mul_assoc]
    _ = _ := by rw [u]; simp [pow_two, mul_assoc]

theorem rewriteCA (v : a*b^2=(b^2)⁻¹*a) :
    a*b*a=(b^2)⁻¹*(a*b)^2*b := by
  have z : Commute ((a*b)^2) (b^2) := by
    apply swapTwice
    rw [mul_assoc, (Commute.self_pow b 2).eq, ← mul_assoc, v, mul_assoc]
  rw [← z.inv_right.eq]; simp [pow_two, mul_assoc]

end KaplanskyCharZeroAndTorsionFreeGroupRings
