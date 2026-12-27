import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {G D : Type*} [Group G] [Group D]

/-- The intersection with a normal subgroup accounts for all relative cosets,
even when the image subgroup itself is not normal. -/
theorem normalCosets (H N : Subgroup G) [N.Normal] :
    H.relIndex (N ⊔ H) = H.relIndex N := by
  let i := Subgroup.quotientSubgroupOfEmbeddingOfLE H
    (show N ≤ N ⊔ H from le_sup_left)
  have hi : Function.Surjective i := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha, b, hb, he⟩ := Subgroup.mem_sup_of_normal_left.mp g.property
    refine ⟨QuotientGroup.mk (⟨a,ha⟩ : N), ?_⟩
    dsimp [i]
    rw [QuotientGroup.eq]
    change a⁻¹ * g.val ∈ H
    rw [← he, inv_mul_cancel_left]
    exact hb
  exact Nat.card_congr (Equiv.ofBijective i ⟨i.injective, hi⟩).symm

theorem mapIndexProduct (det : G →* D) (onto : Function.Surjective det) (H : Subgroup G) :
    H.index = (H.map det).index * H.relIndex det.ker := by
  rw [Subgroup.index_map, MonoidHom.range_eq_top.mpr onto, Subgroup.index_top,
    mul_one, sup_comm, ← normalCosets H det.ker, mul_comm]
  exact (Subgroup.relIndex_mul_index (show H ≤ det.ker ⊔ H from le_sup_right)).symm

theorem adelicIndexBound (det : G →* D) (onto : Function.Surjective det)
    (H : Subgroup G) {d c : ℕ} (hdet : (H.map det).index ≤ d)
    (hsl : H.relIndex det.ker ≤ c) : H.index ≤ d * c := by
  rw [mapIndexProduct det onto H]
  exact Nat.mul_le_mul hdet hsl

end SerreUniformitySiegelAndNonSplitCartan.Adelic
