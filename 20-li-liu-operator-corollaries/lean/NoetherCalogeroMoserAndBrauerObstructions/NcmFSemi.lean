import NoetherCalogeroMoserAndBrauerObstructions.NcmFCyclotomic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L]

def Semi (x : RationalField L 8) : Prop :=
  x ≠ 0 ∧ ∃ a : L, rotation L 8 x = algebraMap L _ a * x

theorem rotate_regular_iff (x : RationalField L 8) :
    x ∈ regularField L 8 ↔ rotation L 8 x = x := by
  rw [regularField, mem_fixedField_iff]
  constructor
  · exact fun h => h _ (Subgroup.mem_zpowers _)
  · intro h σ hσ
    have hs : Subgroup.zpowers (rotation L 8) ≤
        MulAction.stabilizer (RationalField L 8 ≃ₐ[L] RationalField L 8) x :=
      Subgroup.zpowers_le.mpr h
    exact hs hσ

theorem rotation_pow_coordinate (m : ℕ) (i : Fin 8) :
    (rotation L 8 ^ m) (coordinate L 8 i) = coordinate L 8 (i - m • (1 : Fin 8)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, rotateCoordinate, succ_nsmul, sub_add_eq_sub_sub]

theorem rotation_eighth : rotation L 8 ^ 8 = 1 := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ adjoin L (Set.range (coordinate L 8)) := by rw [coordinateGenerate]; exact mem_top
  induction hx using adjoin_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [rotation_pow_coordinate, show (8 : ℕ) • (1 : Fin 8) = 0 by decide, sub_zero]
    rfl
  | algebraMap t => rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add _ _ _ _ h g => rw [map_add, map_add, h, g]
  | mul _ _ _ _ h g => rw [map_mul, map_mul, h, g]
  | inv _ _ h => rw [map_inv₀, map_inv₀, h]

theorem eigenvalue_period (x : RationalField L 8) (a : L)
    (h : rotation L 8 x = algebraMap L _ a * x) (m : ℕ) :
    (rotation L 8 ^ m) x = algebraMap L _ (a ^ m) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, h, ← mul_assoc,
      pow_succ, map_mul]

theorem eigenvalue_eighth (x : RationalField L 8) (a : L) (hx : x ≠ 0)
    (h : rotation L 8 x = algebraMap L _ a * x) : a ^ 8 = 1 := by
  have h8 := eigenvalue_period L x a h 8
  rw [rotation_eighth, AlgEquiv.one_apply] at h8
  apply (algebraMap L (RationalField L 8)).injective
  apply mul_right_cancel₀ hx
  rw [map_one, one_mul, ← h8]

theorem semi_mul {x y : RationalField L 8} (hx : Semi L x) (hy : Semi L y) : Semi L (x * y) := by
  obtain ⟨h₁, a, ha⟩ := hx
  obtain ⟨h₂, b, hb⟩ := hy
  exact ⟨mul_ne_zero h₁ h₂, a*b, by rw [map_mul, ha, hb, map_mul, mul_mul_mul_comm]⟩

theorem semi_fixed {x : RationalField L 8} (hx : x ≠ 0) (h : x ∈ regularField L 8) :
    Semi L x := ⟨hx, 1, by rw [(rotate_regular_iff L x).mp h, map_one, one_mul]⟩

theorem semi_scalar {a : L} (ha : a ≠ 0) :
    Semi L (algebraMap L (RationalField L 8) a) :=
  semi_fixed L ((map_ne_zero_iff _ (algebraMap L (RationalField L 8)).injective).mpr ha)
    ((regularField L 8).algebraMap_mem _)

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
