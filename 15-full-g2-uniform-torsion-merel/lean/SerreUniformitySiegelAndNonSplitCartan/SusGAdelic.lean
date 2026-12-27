import SerreUniformitySiegelAndNonSplitCartan.SusGIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {G D S : Type*} [Group G] [Group D] [Group S]

/-- The large-prime kernel lets a joint small-prime element be corrected
without changing any of its small coordinates. -/
theorem jointCorrection (H : Subgroup G) (f : G →* S) (J : Subgroup S)
    (tail : f.ker ≤ H) (small : J ≤ H.map f) : J.comap f ≤ H := by
  intro x hx
  obtain ⟨y, hy, he⟩ := small (show f x ∈ J from hx)
  have h : y⁻¹ * x ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  simpa using H.mul_mem hy (tail h)

theorem jointAdelicBound (det : G →* D) (onto : Function.Surjective det)
    (H : Subgroup G) (f : det.ker →* S) (full : Function.Surjective f)
    (J : Subgroup S) [J.FiniteIndex] [Subgroup.FiniteIndex (H.map det)]
    (tail : f.ker ≤ H.subgroupOf det.ker)
    (small : J ≤ (H.subgroupOf det.ker).map f) :
    H.FiniteIndex ∧ H.index ≤ (H.map det).index * J.index := by
  have le := jointCorrection _ _ _ tail small
  have : (H.subgroupOf det.ker).FiniteIndex := Subgroup.finiteIndex_of_le le
  constructor
  · constructor
    rw [mapIndexProduct det onto H]
    exact mul_ne_zero (Subgroup.index_ne_zero_of_finite)
      (show (H.subgroupOf det.ker).index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  · apply adelicIndexBound det onto H le_rfl
    exact (Subgroup.index_antitone le).trans_eq (J.index_comap_of_surjective full)

end SerreUniformitySiegelAndNonSplitCartan.Adelic
