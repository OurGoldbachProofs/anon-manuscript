import NoetherCalogeroMoserAndBrauerObstructions.NcmCRationalEmbedding
import NoetherCalogeroMoserAndBrauerObstructions.NcmCFischer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

theorem rationalExt {k E : Type*} [Field k] [Field E]
    (f g : RationalField k 8 →+* E)
    (hs : ∀ a : k, f (algebraMap k (RationalField k 8) a) =
      g (algebraMap k (RationalField k 8) a))
    (hx : ∀ i, f (coordinate k 8 i) = g (coordinate k 8 i))
    (x : RationalField k 8) : f x = g x := by
  have h : x ∈ adjoin k (Set.range (coordinate k 8)) := by
    rw [coordinateGenerate]
    exact mem_top
  induction h using adjoin_induction with
  | mem t ht => obtain ⟨i,rfl⟩ := ht; exact hx i
  | algebraMap t => exact hs t
  | add t u _ _ ht hu => rw [map_add,map_add,ht,hu]
  | inv t _ ht => rw [map_inv₀,map_inv₀,ht]
  | mul t u _ _ ht hu => rw [map_mul,map_mul,ht,hu]

theorem rotateCoefficients (σ : L ≃ₐ[ℚ] L) (x : RationalField L 8) :
    rotation L 8 (coeffAct L σ x) = coeffAct L σ (rotation L 8 x) := by
  let f := (rotation L 8).toRingEquiv.toRingHom
  let g := (coeffAct L σ).toRingEquiv.toRingHom
  refine rationalExt (f.comp g) (g.comp f) ?_ ?_ x
  · intro a
    change rotation L 8 (coeffAct L σ (algebraMap L (RationalField L 8) a)) =
      coeffAct L σ (rotation L 8 (algebraMap L (RationalField L 8) a))
    rw [coeffAct_scalar, AlgEquiv.commutes, AlgEquiv.commutes, coeffAct_scalar]
  · intro i
    change rotation L 8 (coeffAct L σ (coordinate L 8 i)) =
      coeffAct L σ (rotation L 8 (coordinate L 8 i))
    rw [coeffAct_coordinate,rotateCoordinate,coeffAct_coordinate]

def rotationRing (k : Type*) [Field k] : RationalField k 8 →+* RationalField k 8 :=
  (rotation k 8).toRingEquiv.toRingHom

theorem ratExt {E : Type*} [Field E] (f g : RationalField ℚ 8 →+* E)
    (hx : ∀ i, f (coordinate ℚ 8 i) = g (coordinate ℚ 8 i))
    (x : RationalField ℚ 8) : f x = g x := by
  refine rationalExt f g ?_ hx x
  intro a
  exact RingHom.congr_fun (RingHom.ext_rat (f.comp _) (g.comp _)) a

theorem rotateEmbedding (x : RationalField ℚ 8) :
    rotation L 8 (rationalEmbedding L x) = rationalEmbedding L (rotation ℚ 8 x) := by
  let f := (rotation L 8).toRingEquiv.toRingHom
  let g := (rationalEmbedding L).toRingHom
  let h := rotationRing ℚ
  refine ratExt (f.comp g) (g.comp h) ?_ x
  · intro i
    change rotation L 8 (rationalEmbedding L (coordinate ℚ 8 i)) =
      rationalEmbedding L (rotation ℚ 8 (coordinate ℚ 8 i))
    rw [rationalEmbedding_coordinate,rotateCoordinate,rotateCoordinate,rationalEmbedding_coordinate]

theorem memRegular {k : Type*} [Field k] (x : RationalField k 8) :
    x ∈ regularField k 8 ↔ rotation k 8 x = x := by
  constructor
  · intro h
    exact (mem_fixedField_iff _ x).mp h _ (Subgroup.mem_zpowers _)
  · intro h
    have hle : adjoin k {x} ≤ regularField k 8 := by
      rw [regularField, le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
        IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      induction hy using adjoin_induction with
      | mem a ha => rw [Set.mem_singleton_iff.mp ha,h]
      | algebraMap t => exact AlgEquiv.commutes _ _
      | add t u _ _ ht hu => rw [map_add,ht,hu]
      | inv t _ ht => rw [map_inv₀,ht]
      | mul t u _ _ ht hu => rw [map_mul,ht,hu]
    exact hle (mem_adjoin_simple_self _ _)

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
