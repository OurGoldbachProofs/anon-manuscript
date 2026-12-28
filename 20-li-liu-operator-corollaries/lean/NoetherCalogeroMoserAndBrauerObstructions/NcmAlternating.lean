import NoetherCalogeroMoserAndBrauerObstructions.NcmSymmetricBasis
import NoetherCalogeroMoserAndBrauerObstructions.NcmOrientedCoefficient
import NoetherCalogeroMoserAndBrauerObstructions.NcmFFirstCoefficient
import NoetherCalogeroMoserAndBrauerObstructions.NcmFOrientationGenerator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k] (n : ℕ)

theorem binary_basis [CharP k 2] (hn : 2 ≤ n) :
    altField k n = IntermediateField.adjoin k
      (Set.range (orientedTuple k n (berlekampRoot k n))) := by
  apply oriented_basis k n hn _ (berlekampRoot_mem_alt k n) (berlekamp_generator k n hn)
  intro L hp _
  rw [← berlekamp_spectral_equation k n hn]
  exact L.add_mem (pow_mem hp _) hp

theorem square_basis (hn : 2 ≤ n) (h₂ : (2 : k) ≠ 0) :
    ∃ p : ratField k n, p ^ 2 = orientDet (spectral (rootVar k n)) ∧
      altField k n = IntermediateField.adjoin k (Set.range (orientedTuple k n p)) := by
  obtain ⟨p,hp,he,hs⟩ := spectral_orientation_generator k n hn h₂ (orientation_nonzero k n)
  refine ⟨p,he,oriented_basis k n hn p hp hs ?_⟩
  intro L h h'
  exact recover_first_from_det k n h₂ L (by rw [orientDet, ← he]; exact pow_mem h 2) h'

theorem alternating_basis (hn : 2 ≤ n) :
    ∃ p : ratField k n, altField k n =
      IntermediateField.adjoin k (Set.range (orientedTuple k n p)) := by
  by_cases h : (2 : k) = 0
  · let : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    exact ⟨_,binary_basis k n hn⟩
  obtain ⟨p,_,he⟩ := square_basis k n hn h
  exact ⟨p,he⟩

theorem alternating_small (hn : n < 2) : altField k n = symField k n := by
  let : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
  apply le_antisymm _ (symField_le_altField k n)
  intro x _
  apply (mem_symField k n x).mpr
  intro σ
  have he : σ = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  rw [he, map_one]
  rfl

/-- An isomorphism in every characteristic, including the empty configuration. -/
def alternatingEquiv : altField k n ≃ₐ[k] ratField k n :=
  if h : 2 ≤ n then
    permFixedEquiv k n (alternatingGroup (Fin n))
      (orientedTuple k n (alternating_basis k n h).choose) (alternating_basis k n h).choose_spec
  else
    (IntermediateField.equivOfEq (alternating_small k n (by omega))).trans (symmetricEquiv k n)

theorem noether_alternating_purely_transcendental :
    Nonempty (↥(altField k n) ≃ₐ[k] FractionRing (MvPolynomial (Fin n) k)) :=
  ⟨alternatingEquiv k n⟩

end

end NoetherCalogeroMoserAndBrauerObstructions
