import NoetherCalogeroMoserAndBrauerObstructions.NcmFOddParameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem odd_substitution (e m : ℕ) (he : scaleDegree n e = 2*m + 1)
    (t : ratField k n) (ht : t ≠ 0) (ht' : scaleWeight e (y k n) = t ^ 2)
    (s : ratField k n) (hs : s ≠ 0) (hs' : s = (∑ i, y k n i)^m / t) :
    ∃ f : ratField k n →ₐ[k] ratField k n, ∀ i, f (rootVar k n i) = s * y k n i := by
  let z := fun i => s * y k n i
  let L := adjoin k (Set.range z)
  have hm : ∀ i, z i ∈ L := fun i => subset_adjoin _ _ (Set.mem_range_self i)
  have hsm := odd_scale_field k n e m he t ht ht' s hs hs' L hm
  have hc : (⊤ : IntermediateField k (ratField k n)) ≤ L.comap (substitute k n) := by
    rw [← show adjoin k (Set.range (rootVar k n)) = ⊤ from Cyclic.coordinateGenerate k n,
      adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    change substitute k n (rootVar k n i) ∈ L
    rw [substitute_root]
    have h := L.div_mem (hm i) hsm
    rwa [show z i = s * y k n i by rfl, mul_div_cancel_left₀ _ hs] at h
  have hb : base k n ≤ L := map_le_iff_le_comap.mpr (le_top.trans hc)
  have ha := (signed_basis k n L hb z rfl).1
  refine ⟨L.val.comp ha.aevalEquivField.toAlgHom, ?_⟩
  intro i
  change (ha.aevalEquivField (rootVar k n i) : ratField k n) = z i
  rw [rootVar, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

theorem scale_weight_image (e : ℕ) (f : ratField k n →ₐ[k] ratField k n)
    (s : ratField k n) (hf : ∀ i, f (rootVar k n i) = s * y k n i) :
    f (scaleWeight e (rootVar k n)) = s ^ scaleDegree n e * scaleWeight e (y k n) := by
  rw [← scaleWeight_dilate]
  simp only [scaleWeight, map_mul, map_prod, map_sub, map_pow, hf]

theorem scale_field_image (e m : ℕ) (he : scaleDegree n e = 2*m + 1)
    (t : ratField k n) (ht : t ≠ 0) (ht' : scaleWeight e (y k n) = t ^ 2)
    (s : ratField k n) (hs : s ≠ 0) (hs' : s = (∑ i, y k n i)^m / t)
    (f : ratField k n →ₐ[k] ratField k n) (hf : ∀ i, f (rootVar k n i) = s * y k n i) :
    s ∈ (symField k n).map f := by
  have h := (map_mem_map _ f).mpr (scaleWeight_mem_sym k n e)
  rw [scale_weight_image k n e f s hf, he, ht'] at h
  have hu := (map_mem_map _ f).mpr (root_sum_mem_sym k n)
  simp only [map_sum, hf, ← Finset.mul_sum] at hu
  rw [← scale_recovery _ _ _ m ht hs hs']
  exact IntermediateField.div_mem _ (pow_mem hu _) h

end

end NoetherCalogeroMoserAndBrauerObstructions
