import NoetherCalogeroMoserAndBrauerObstructions.NcmCFischer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

variable (k : Type*) [Field k]

theorem rotationPeriod : rotation k 8 ^ 8 = 1 := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range (coordinate k 8)) := by
    rw [coordinateGenerate]
    exact IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [pow_succ' (rotation k 8) 7, pow_succ' (rotation k 8) 6, pow_succ' (rotation k 8) 5, pow_succ' (rotation k 8) 4, pow_succ' (rotation k 8) 3, pow_succ' (rotation k 8) 2, pow_succ' (rotation k 8) 1, pow_succ' (rotation k 8) 0]
    simp only [pow_zero, AlgEquiv.mul_apply, AlgEquiv.one_apply,rotateCoordinate]
    congr 1
    revert i
    decide
  | algebraMap a => rw [AlgEquiv.commutes,AlgEquiv.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | inv a _ ha => rw [map_inv₀,map_inv₀,ha]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]

theorem regularIntegral : Algebra.IsAlgebraic (regularField k 8) (RationalField k 8) := by
  have h : IsOfFinOrder (rotation k 8) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨8,by decide,rotationPeriod k⟩
  have hf : Finite (Subgroup.zpowers (rotation k 8)) := h.finite_zpowers
  exact ⟨fun x => (FixedPoints.isIntegral (Subgroup.zpowers (rotation k 8))
    (RationalField k 8) x).isAlgebraic⟩

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
