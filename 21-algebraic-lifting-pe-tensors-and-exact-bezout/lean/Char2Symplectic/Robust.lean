import Char2Symplectic.Certificates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Selection
open Matrix
variable {κ F E : Type} [Field F] [Fintype F] [Fintype κ] [AddCommGroup E] [Module F E]

/-- Delete a single coordinate in each block. -/
def puncture (a : F) : (F → F) →ₗ[F] (Fˣ → F) where
  toFun x j := x (a + j.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sharp uniform criterion in dimension q. The diagonal family alone tests
robustness against every linear background and every invertible direction. -/
theorem robust [DecidableEq F] (X : κ → E →ₗ[F] (F → F)) :
    (∃ a : κ → F, ∀ v, (∀ i, ∀ j, j ≠ a i → X i v j = 0) → v = 0) ↔
    ∀ (Z : κ → E →ₗ[F] (F → F)) (B : κ → Matrix F F F),
      (∀ i, (B i).det ≠ 0) → ∃ z, Success X Z B z := by
  constructor
  · rintro ⟨a,ha⟩ Z B hB
    let P := fun i => (puncture (a i)).comp ((B i)⁻¹).mulVecLin
    have hr : Fintype.card Fˣ < Fintype.card F := by
      rw [Fintype.card_units]
      have := Fintype.one_lt_card (α := F)
      omega
    apply compressed X Z B P hr
    intro v hv
    apply ha
    intro i j hj
    let u : Fˣ := Units.mk0 (j-a i) (sub_ne_zero.mpr hj)
    have h : puncture (a i) ((B i)⁻¹ *ᵥ B i *ᵥ X i v) = 0 := hv i
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB i)),one_mulVec] at h
    have hh : X i v (a i + (j - a i)) = 0 := congrFun h u
    rwa [add_sub_cancel] at hh
  intro h
  let Z := fun i => (diagonal (fun j : F => -j)).mulVecLin.comp (X i)
  obtain ⟨a,ha⟩ := h Z (fun _ => 1) (by simp)
  refine ⟨a, fun v hv => ha v fun i => ?_⟩
  rw [smul_mulVec,one_mulVec]
  change diagonal (fun j : F => -j) *ᵥ X i v + _ = _
  funext j
  rw [Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  by_cases hj : j = a i
  · rw [hj,neg_mul,neg_add_cancel]
  rw [hv i j hj,mul_zero,mul_zero,add_zero]

end Char2Symplectic.Selection
