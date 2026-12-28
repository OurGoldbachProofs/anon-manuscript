import NoetherCalogeroMoserAndBrauerObstructions.NcmCExtendRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

def regularInclusion (k : Type*) [Field k] : regularField k 8 →+* RationalField k 8 :=
  (regularField k 8).val.toRingHom

variable (e : regularField ℚ 8 ≃ₐ[ℚ] RationalField ℚ 8)

def liftEmbedding : RationalField ℚ 8 →+* RationalField L 8 :=
  (rationalEmbedding L).toRingHom.comp
    ((regularInclusion ℚ).comp e.symm.toRingEquiv.toRingHom)

def liftFamily (i : Fin 8) : RationalField L 8 :=
  liftEmbedding L e (coordinate ℚ 8 i)

theorem liftFamily_fixed (τ : L ≃ₐ[ℚ] L) (i : Fin 8) :
    coeffAct L τ (liftFamily L e i) = liftFamily L e i := fixedRational L τ _

theorem imageLiesIn (K : IntermediateField L (RationalField L 8))
    (f : RationalField ℚ 8 →+* RationalField L 8)
    (h : ∀ i, f (coordinate ℚ 8 i) ∈ K) (x : RationalField ℚ 8) : f x ∈ K := by
  have hq : ∀ φ : ℚ →+* RationalField L 8, ∀ a, φ a ∈ K := by
    intro φ a
    rw [RingHom.ext_rat φ ((algebraMap L (RationalField L 8)).comp (algebraMap ℚ L))]
    exact K.algebraMap_mem _
  have hs : ∀ {k : Type} [Field k] (g : RationalField k 8 →+* RationalField L 8),
      (∀ i, g (coordinate k 8 i) ∈ K) →
      (∀ a, g (algebraMap k (RationalField k 8) a) ∈ K) →
      ∀ y, g y ∈ K := by
    intro k _ g hg ha y
    have hy : y ∈ adjoin k (Set.range (coordinate k 8)) := by
      rw [coordinateGenerate]
      exact mem_top
    induction hy using adjoin_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact hg i
    | algebraMap t => exact ha t
    | add t u _ _ ht hu => rw [map_add]; exact K.add_mem ht hu
    | inv t _ ht => rw [map_inv₀]; exact K.inv_mem ht
    | mul t u _ _ ht hu => rw [map_mul]; exact K.mul_mem ht hu
  refine hs f h ?_ x
  intro a
  exact hq (f.comp _) a

theorem liftGenerate [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    regularField L 8 = adjoin L (Set.range (liftFamily L e)) := by
  apply le_antisymm
  · apply cyclicBaseChange L
    intro v hv
    have h := imageLiesIn L (adjoin L (Set.range (liftFamily L e))) (liftEmbedding L e)
      (fun i => subset_adjoin _ _ ⟨i,rfl⟩) (e ⟨v,hv⟩)
    change rationalEmbedding L (regularInclusion ℚ (e.symm (e ⟨v,hv⟩))) ∈ _ at h
    rw [AlgEquiv.symm_apply_apply] at h
    exact h
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (rationalRegular L _).mpr (e.symm (coordinate ℚ 8 i)).property

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
