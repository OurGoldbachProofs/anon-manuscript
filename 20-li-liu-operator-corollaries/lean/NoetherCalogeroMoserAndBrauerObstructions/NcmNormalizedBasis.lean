import NoetherCalogeroMoserAndBrauerObstructions.NcmNormalizedOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix Equiv.Perm Finset
variable (k : Type*) [Field k] (n : ℕ)

/-- Recover the first coefficient directly from (2.7), without division. -/
theorem normalized_elimination (hn : 2 ≤ n) (p : ratField k n)
    (h : p^2 + p = orientationSeries (rootVar k n))
    (L : IntermediateField k (ratField k n)) (hp : p ∈ L)
    (ht : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L) :
    (spectral (rootVar k n)).charpoly.coeff (n-2) ∈ L := by
  let f (j : ℕ) : ratField k n :=
    4^j * (spectral (rootVar k n)).charpoly.coeff (n-2*(j+1))
  have hs : ∑ j ∈ (range (n/2)).erase 0, f j ∈ L := by
    apply L.sum_mem
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    rw [mem_range] at hj'
    exact L.mul_mem (pow_mem (show (4 : ratField k n) ∈ L from by
      simpa only [map_ofNat] using L.algebraMap_mem 4) _)
      (recover_coefficients k n L ht _ (by omega) (by omega))
  have ha : ∑ j ∈ range (n/2), f j ∈ L := by
    change orientationSeries (rootVar k n) ∈ L
    rw [← h]
    exact L.add_mem (pow_mem hp 2) hp
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < n/2))] at ha
  have hb := L.sub_mem ha hs
  rw [add_sub_cancel_right] at hb
  simpa [f] using hb

/-- Either root of the orientation polynomial can be used as the first
coefficient coordinate, in every characteristic. -/
theorem normalized_basis (hn : 2 ≤ n) (p : ratField k n)
    (h : p^2 + p = orientationSeries (rootVar k n)) :
    altField k n = IntermediateField.adjoin k (Set.range (orientedTuple k n p)) := by
  obtain ⟨q,hq,hm,hs,_⟩ := normalized_orientation k n hn
  have e : (p-q) * (p-(-1-q)) = 0 := by
    calc
      _ = p^2+p-(q^2+q) := by ring
      _ = 0 := by rw [h,hq,sub_self]
  have hflip : p ∈ altField k n ∧
      ∀ σ : Equiv.Perm (Fin n), sign σ = -1 → permAction k n σ p = -1-p := by
    rcases mul_eq_zero.mp e with h₁ | h₁
    · rw [sub_eq_zero.mp h₁]
      exact ⟨hm,hs⟩
    · rw [sub_eq_zero.mp h₁]
      refine ⟨(altField k n).sub_mem (neg_mem (one_mem _)) hm,?_⟩
      intro σ hσ
      rw [map_sub,map_neg,map_one,hs σ hσ]
  apply oriented_basis k n hn p hflip.1 _ (normalized_elimination k n hn p h)
  intro L hL hp
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨τ,hτ⟩ := sign_surjective (Fin n) (-1)
  apply altField_le_of_generator k n L hL p hflip.1 hp τ hτ
  rw [hflip.2 τ hτ]
  exact normalized_separation k n p h

/-- Equations (2.1) through (2.7) yield a parametrization after replacing
the first spectral coefficient by the normalized orientation. -/
def normalizedEquiv (hn : 2 ≤ n) : altField k n ≃ₐ[k] ratField k n :=
  let h := normalized_orientation k n hn
  permFixedEquiv k n (alternatingGroup (Fin n)) (orientedTuple k n h.choose)
    (normalized_basis k n hn h.choose h.choose_spec.1)

end

end NoetherCalogeroMoserAndBrauerObstructions
