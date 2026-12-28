import NoetherCalogeroMoserAndBrauerObstructions.NcmFOddTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem transfer_odd_parameter (T : IntermediateField k (ratField k n))
    (hT : symField k n ≤ T) (hc : scaleCompatible k n T)
    (f : ratField k n →ₐ[k] ratField k n) (m : ℕ)
    (t s : ratField k n) (hs : s ≠ 0) (hs' : s = (∑ i, y k n i)^m / t)
    (hf : ∀ i, f (rootVar k n i) = s * y k n i) (hm : s ∈ (symField k n).map f) :
    T.map (substitute k n) ⊔ adjoin k {t} = T.map f := by
  have hh := (map_mem_map _ (substitute k n)).mpr (hT (root_sum_mem_sym k n))
  simp only [map_sum, substitute_root] at hh
  have hm' := map_mono f hT hm
  have hu : T.map (substitute k n) ≤ T.map f := by
    refine hc (substitute k n) f s⁻¹ ?_ _ (inv_mem hm') le_rfl
    intro i
    rw [hf, substitute_root, inv_mul_cancel_left₀ hs]
  apply le_antisymm
  · apply sup_le hu
    apply adjoin_simple_le_iff.mpr
    have ht : (∑ i, y k n i)^m / s = t := by
      have ht0 : t ≠ 0 := fun ht => hs (by rw [hs', ht, div_zero])
      rw [div_eq_iff hs, mul_comm t, (eq_div_iff ht0).mp hs']
    exact ht ▸ (T.map f).div_mem (pow_mem (hu hh) m) hm'
  · let L := T.map (substitute k n) ⊔ adjoin k {t}
    have hl : T.map (substitute k n) ≤ L := le_sup_left
    have hr : adjoin k {t} ≤ L := le_sup_right
    apply hc f (substitute k n) s _ L _ hl
    · intro i; rw [hf, substitute_root]
    · rw [hs']
      exact L.div_mem (pow_mem (hl hh) _) (hr (mem_adjoin_simple_self k t))

theorem odd_cover_equiv (hn : Odd n) (e : ℕ) (T : IntermediateField k (ratField k n))
    (hT : symField k n ≤ T) (hc : scaleCompatible k n T) (u : T ≃ₐ[k] ratField k n) :
    Nonempty (↥(T.map (substitute k n) ⊔ adjoin k {productRoot k n * delta k n ^ e})
      ≃ₐ[k] ratField k n) := by
  obtain ⟨m, he⟩ := scaleDegree_odd e hn
  let t := productRoot k n * delta k n ^ e
  let s := (∑ i, y k n i)^m / t
  have ht : t ≠ 0 := mul_ne_zero (productRoot_ne k n) (pow_ne_zero _ (delta_ne k n))
  have hs : s ≠ 0 := div_ne_zero (pow_ne_zero m (y_sum_nonzero k n hn.pos)) ht
  obtain ⟨f,hf⟩ := odd_substitution k n e m he t ht (scaleWeight_substitute k n e) s hs rfl
  have hm := scale_field_image k n e m he t ht (scaleWeight_substitute k n e) s hs rfl f hf
  have h := transfer_odd_parameter k n T hT hc f m t s hs rfl hf hm
  exact ⟨(equivOfEq h).trans ((T.equivMap f).symm.trans u)⟩

end

end NoetherCalogeroMoserAndBrauerObstructions
