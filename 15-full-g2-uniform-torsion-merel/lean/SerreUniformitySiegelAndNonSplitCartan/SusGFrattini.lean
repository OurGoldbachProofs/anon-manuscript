import SerreUniformitySiegelAndNonSplitCartan.SusGKernelStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {p r : ℕ} [NeZero r]

/-- Congruence approximation needs surjectivity only onto the residual image. -/
theorem approximateSL (hp : p.Prime) (h5 : 5 ≤ p) (hr : p ∣ r)
    (H : Subgroup SL(2, ZMod r)) (surj : ∀ y : SL(2, ZMod r),
      ∃ x ∈ H, SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) x =
        SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) y)
    {n : ℕ} (hn : 1 ≤ n) (g : SL(2, ZMod r)) :
    ∃ x ∈ H, (p : Mat (ZMod r))^n ∣ g.val - x.val := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨x,hx,he⟩ := surj g
    exact ⟨x,hx, by rw [pow_one]; exact liftedDifference hr he.symm⟩
  | succ n hn ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨v,hv,h⟩ := matchKernel hp h5 hr H surj hn _ (differenceAfterDivision _ g x he)
    refine ⟨v*x, H.mul_mem hv hx, ?_⟩
    have ht := h.mul_right x.val
    have heq : (g*x⁻¹).val * x.val = g.val :=
      congrArg Subtype.val (inv_mul_cancel_right g x)
    rw [sub_mul, heq] at ht
    exact ht

/-- Serre lifting at all finite prime powers. -/
theorem serreFrattini [Fact p.Prime] (h5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    (H : Subgroup SL(2, ZMod (p^k)))
    (surj : Function.Surjective
      ((SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (show k ≠ 0 by omega)) (ZMod p))).comp H.subtype)) :
    H = ⊤ := by
  let hr := dvd_pow_self p (show k ≠ 0 by omega)
  let f : SL(2, ZMod (p^k)) →* SL(2, ZMod p) :=
    SpecialLinearGroup.map (ZMod.castHom hr (ZMod p))
  have lift (y : SL(2, ZMod (p^k))) : ∃ x ∈ H, f x = f y := by
    obtain ⟨x, hx⟩ := surj (f y)
    exact ⟨x.val, x.property, hx⟩
  apply top_unique
  intro g _
  obtain ⟨x,hx,he⟩ := approximateSL Fact.out h5 hr H lift hk g
  rw [← Nat.cast_pow, CharP.cast_eq_zero _ (p ^ k), zero_dvd_iff, sub_eq_zero] at he
  exact (Subtype.ext he : g = x).symm ▸ hx

end SerreUniformitySiegelAndNonSplitCartan.Adelic
