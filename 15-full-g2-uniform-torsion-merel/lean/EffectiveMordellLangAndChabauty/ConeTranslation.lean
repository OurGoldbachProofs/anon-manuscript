module

public import EffectiveMordellLangAndChabauty.MordellLangInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open scoped RealInnerProductSpace

variable {g d r : ℕ} {C : ℝ}

/-- The extra terms coming from a change of origin have one common
coefficient. Retaining the nonnegative square of the shift costs no
increase in the constant term. -/
lemma translateMumfordScalar {x y z s E : ℝ} (hg : 2 ≤ g) (he : 0 ≤ E) (hs : -E ≤ s)
    (h : z + s ≤ (x + y + 2 * s) / (2 * g) + C) :
    z ≤ (x + y) / (2 * g) + C + E := by
  have g₂ : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have gp : (0 : ℝ) < 2 * g := by linarith only [g₂]
  have t := (le_div_iff₀ gp).mp (show z + s - C ≤ (x + y + 2 * s) / (2 * g) by
    linarith only [h])
  have a := mul_nonneg (show 0 ≤ E + s by linarith only [hs])
    (show 0 ≤ 2 * (g : ℝ) - 2 by linarith only [g₂])
  have b : z - C - E ≤ (x + y) / (2 * g) := by
    apply (le_div_iff₀ gp).mpr
    linarith only [a, t, he]
  linarith only [b]

/-- Translate a centered inequality in a possibly larger ambient
Jacobian. The translation vector need not belong to the subgroup. -/
theorem translateMumfordPair (x y b : RankSpace d) (hg : 2 ≤ g)
    (h : ⟪x + b, y + b⟫ ≤ (‖x + b‖ ^ 2 + ‖y + b‖ ^ 2) / (2 * g) + C) :
    ⟪x, y⟫ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * g) + C + ‖b‖ * (‖x‖ + ‖y‖) := by
  let s := ⟪x, b⟫ + ⟪y, b⟫ + ‖b‖ ^ 2
  have hs : -(‖b‖ * (‖x‖ + ‖y‖)) ≤ s := by
    dsimp [s]
    linarith only [neg_le_of_abs_le (abs_real_inner_le_norm x b),
      neg_le_of_abs_le (abs_real_inner_le_norm y b), sq_nonneg ‖b‖]
  apply translateMumfordScalar hg (by positivity) hs
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y b,
    real_inner_self_eq_norm_sq, norm_add_sq_real, norm_add_sq_real] at h
  dsimp [s]
  convert h using 1 <;> ring

variable {G : Type*} [AddCommGroup G]

/-- Change from canonical centering to coordinates on a given group.
The isometry may have positive codimension. -/
theorem mumfordAtOrigin (v : G →+ RankSpace r) (S : Set G)
    (j : RankSpace r →ₗᵢ[ℝ] RankSpace d) (b : RankSpace d)
    (hg : 2 ≤ g) (hc : 0 ≤ C)
    (centered : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      ⟪j (v P) + b, j (v Q) + b⟫ ≤
        (‖j (v P) + b‖ ^ 2 + ‖j (v Q) + b‖ ^ 2) / (2 * g) + C) :
    MumfordDiagonal v S g C ‖b‖ := by
  refine ⟨hg, hc, norm_nonneg b, ?_⟩
  intro P hp Q hq hn
  have h := translateMumfordPair _ _ _ hg (centered P hp Q hq hn)
  simpa only [j.inner_map_map, j.norm_map, ntSquare] using h


#print axioms translateMumfordScalar
#print axioms translateMumfordPair
#print axioms mumfordAtOrigin

end EffectiveMordellLangAndChabauty
