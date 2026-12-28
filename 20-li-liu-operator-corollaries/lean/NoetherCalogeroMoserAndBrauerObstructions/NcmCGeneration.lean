import NoetherCalogeroMoserAndBrauerObstructions.NcmCEigenvectors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable {n : ℕ} [NeZero n] {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem firstPowerMem (y : Fin n → E) :
    y 1 ^ n ∈ adjoin k (Set.range (parameters y)) := by
  have h : parameters y 1 ∈ adjoin k (Set.range (parameters y)) :=
    subset_adjoin k _ ⟨1,rfl⟩
  simpa [parameters] using h

theorem restoreFrequency (y : Fin n → E) (h : y 1 ≠ 0) (j : Fin n) :
    y j ∈ (adjoin k (Set.range (parameters y)))⟮y 1⟯ := by
  let K := adjoin k (Set.range (parameters y))
  have hu : y 1 ∈ K⟮y 1⟯ := mem_adjoin_simple_self _ _
  by_cases hj : j = 1
  · exact hj.symm ▸ hu
  have h1 : parameters y j ∈ K := subset_adjoin k _ ⟨j,rfl⟩
  have h2 : parameters y j ∈ K⟮y 1⟯ := (K⟮y 1⟯).algebraMap_mem (⟨_,h1⟩ : K)
  rw [parameters, ite_eq_right hj] at h2
  have h3 := mul_mem h2 (pow_mem hu j.val)
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ h)] at h3

theorem generateOverParameters {a : k} (ha : IsPrimitiveRoot a n) (x : Fin n → E)
    (hx : LinearIndependent k x) (hg : adjoin k (Set.range x) = ⊤) :
    let y := frequency (algebraMap k E a) x
    (adjoin k (Set.range (parameters y)))⟮y 1⟯ = ⊤ := by
  let z := algebraMap k E a
  let y := frequency z x
  let K := adjoin k (Set.range (parameters y))
  let L := K⟮y 1⟯
  have hz : IsPrimitiveRoot z n := ha.map_of_injective (algebraMap k E).injective
  have hz' : z ∈ L := L.algebraMap_mem (⟨z,K.algebraMap_mem a⟩ : K)
  have hy : y 1 ≠ 0 := frequency_ne_zero hx a 1
  have hxi (i : Fin n) : x i ∈ L := by
    rw [← fourierInversion hz x i]
    apply L.div_mem _ (L.natCast_mem _)
    exact L.sum_mem fun j _ => L.div_mem (restoreFrequency y hy j)
      (pow_mem (pow_mem hz' _) _)
  have hle : adjoin k (Set.range x) ≤ L.restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hxi i
  rw [hg] at hle
  exact top_unique (fun v _ => hle (show v ∈ (⊤ : IntermediateField k E) from mem_top))

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
