import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {G D : Type*} [Group G] [Group D]

/-- The obstruction to combining two full projections is exactly a common quotient.
The separation hypothesis is needed only for normal subgroups of the two factors. -/
theorem separatedProduct (H : Subgroup (G × D))
    (surj₁ : Function.Surjective (Prod.fst ∘ H.subtype))
    (surj₂ : Function.Surjective (Prod.snd ∘ H.subtype))
    (disjoint : ∀ (A : Subgroup G) (B : Subgroup D) [A.Normal] [B.Normal],
      (G ⧸ A ≃* D ⧸ B) → A = ⊤) : H = ⊤ := by
  have := Subgroup.normal_goursatFst surj₁
  have := Subgroup.normal_goursatSnd surj₂
  obtain ⟨e, _⟩ := Subgroup.goursat_surjective surj₁ surj₂
  have hG := disjoint _ _ e
  apply top_unique
  rintro ⟨a,b⟩ _
  obtain ⟨⟨⟨x,y⟩,hxy⟩, hy⟩ := surj₂ b
  change y = b at hy
  subst y
  have h : (a*x⁻¹, (1 : D)) ∈ H := Subgroup.mem_goursatFst.mp (by rw [hG]; exact Subgroup.mem_top _)
  simpa [Prod.mul_def] using H.mul_mem h hxy

end SerreUniformitySiegelAndNonSplitCartan.Adelic
