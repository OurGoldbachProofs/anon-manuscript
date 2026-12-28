import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquareDescent
import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquareOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Polynomial

theorem liftOrbit (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K) :
    ∃ p : K[X], Polynomial.map (algebraMap K (ratField k n)) p = orbitPoly k n := by
  obtain ⟨q,hq⟩ := liftSquarePoly k n K hK
  refine ⟨q.comp (X ^ 2), ?_⟩
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hq, orbitPoly_factor,
    squarePoly, prod_comp]
  exact Finset.prod_congr rfl fun i _ => by rw [sub_comp, X_comp, C_comp]

theorem splittingOrbit (K : IntermediateField k (ratField k n)) (p : K[X])
    (hp : Polynomial.map (algebraMap K (ratField k n)) p = orbitPoly k n) :
    IsSplittingField K (ratField k n) p := by
  constructor
  · rw [hp,orbitPoly]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  · have hs : Set.range (rootVar k n) ⊆ p.rootSet (ratField k n) := by
      rintro _ ⟨i,rfl⟩
      rw [mem_rootSet', aeval_def, ← eval_map, hp, orbitRoot]
      exact ⟨orbitPoly_ne k n, i, rfl⟩
    have halt : ∀ x ∈ p.rootSet (ratField k n), IsAlgebraic K x := by
      intro x hx
      have hm := mem_rootSet'.mp hx
      exact ⟨p, fun he => hm.1 (by rw [he, Polynomial.map_zero]), hm.2⟩
    apply (adjoin_eq_top_iff_of_isAlgebraic halt).mp
    apply top_unique
    rw [← show adjoin K (Set.range (rootVar k n)) = ⊤ from
      adjoin_eq_top_of_adjoin_eq_top k (Cyclic.coordinateGenerate k n)]
    exact adjoin_le_iff.mpr (fun _ h => subset_adjoin _ _ (hs h))

theorem signedGalois (h₂ : (2 : k) ≠ 0)
    (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K) :
    FiniteDimensional K (ratField k n) ∧ IsGalois K (ratField k n) := by
  obtain ⟨p,hp⟩ := liftOrbit k n K hK
  have h := splittingOrbit k n K p hp
  refine ⟨IsSplittingField.finiteDimensional _ p,
    IsGalois.of_separable_splitting_field (p := p) ?_⟩
  rw [← separable_map (algebraMap K (ratField k n)), hp, orbitPoly]
  exact separable_prod_X_sub_C_iff.mpr (signedRoot_injective k n h₂)

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
