import NoetherCalogeroMoserAndBrauerObstructions.NcmFBerlekamp
import NoetherCalogeroMoserAndBrauerObstructions.NcmFSpectralOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

/-- The square root of the orientation determinant generates the extension
over the full symmetric field whenever that determinant is nonzero. -/
theorem spectral_orientation_generator (hn : 2 ≤ n) (h₂ : (2 : k) ≠ 0)
    (hd : (1 - (2 : ratField k n) • spectral (rootVar k n)).det ≠ 0) :
    ∃ p : ratField k n, p ∈ altField k n ∧
      p ^ 2 = (1 - (2 : ratField k n) • spectral (rootVar k n)).det ∧
      ∀ K : IntermediateField k (ratField k n), symField k n ≤ K → p ∈ K → altField k n ≤ K := by
  obtain ⟨p, hp, hsign⟩ := spectral_orientation_root k n h₂
  have hne : p ≠ 0 := by
    intro h
    exact hd (hp.symm.trans (by rw [h, zero_pow (by decide : 2 ≠ 0)]))
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨τ, hτ⟩ := sign_surjective (Fin n) (-1)
  have hm := signGenerator_mem k n p hsign
  refine ⟨p, hm, hp, ?_⟩
  intro K hK hpK
  exact altField_le_of_generator k n K hK p hm hpK τ hτ
    (signGenerator_odd_ne k n p hne hsign h₂ τ hτ)

theorem berlekamp_generator [CharP k 2] (hn : 2 ≤ n)
    (K : IntermediateField k (ratField k n)) (hK : symField k n ≤ K)
    (hpK : berlekampRoot k n ∈ K) : altField k n ≤ K := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨τ, hτ⟩ := sign_surjective (Fin n) (-1)
  exact altField_le_of_generator k n K hK (berlekampRoot k n) (berlekampRoot_mem_alt k n)
    hpK τ hτ (berlekampRoot_odd_ne k n τ hτ)

end

end NoetherCalogeroMoserAndBrauerObstructions
