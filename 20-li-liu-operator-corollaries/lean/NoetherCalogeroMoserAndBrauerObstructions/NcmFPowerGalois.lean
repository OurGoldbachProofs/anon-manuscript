import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField Polynomial

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

theorem descend_orbit (K : IntermediateField k (ratField k n)) (hK : powerBase k m n ≤ K) :
    ∃ p : K[X], Polynomial.map (algebraMap K (ratField k n)) p = orbit k m n := by
  let q : (ratField k n)[X] := ∏ i, (X - C (rootVar k n i))
  have hs (d : ℕ) : q.coeff d ∈ symField k n := by
    apply (mem_symField k n _).mpr
    intro σ
    let f := (permAction k n σ).toRingEquiv.toRingHom
    have he : q.map f = q := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Fintype.prod_equiv σ _ _ fun i => congrArg (fun y => X - C y)
        (permAction_rootVar k n σ i)
    change f _ = _
    rw [← coeff_map, he]
  let r := q.map (powerMap k m n).toRingHom
  have hl : r ∈ lifts (algebraMap K (ratField k n)) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro d
    have hr : r.coeff d ∈ K := by
      unfold r
      rw [coeff_map]
      exact hK ((map_mem_map _ _).mpr (hs d))
    exact ⟨⟨_,hr⟩, rfl⟩
  obtain ⟨u,hu⟩ := hl
  change Polynomial.map (algebraMap K (ratField k n)) u = r at hu
  refine ⟨u.comp (X ^ m), ?_⟩
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hu]
  simp only [r, q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, prod_comp,
    sub_comp, X_comp, C_comp, orbit]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun a => X ^ m - C a) (powerMap_root k m n i)

theorem powerGalois {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (K : IntermediateField k (ratField k n)) (hK : powerBase k m n ≤ K) :
    FiniteDimensional K (ratField k n) ∧ IsGalois K (ratField k n) := by
  obtain ⟨p,hp⟩ := descend_orbit k m n K hK
  have h : IsSplittingField K (ratField k n) p := by
    constructor
    · rw [hp, orbit_factor k m n hz]
      exact Splits.prod fun i _ => Splits.X_sub_C _
    · have hs : Set.range (rootVar k n) ⊆ p.rootSet (ratField k n) := by
        rintro _ ⟨i,rfl⟩
        rw [mem_rootSet', aeval_def, ← eval_map, hp, orbit_eval]
        exact ⟨orbit_nonzero k m n, i, rfl⟩
      have halt : ∀ x ∈ p.rootSet (ratField k n), IsAlgebraic K x := by
        intro x hx
        have hm := mem_rootSet'.mp hx
        exact ⟨p, fun he => hm.1 (by rw [he, Polynomial.map_zero]), hm.2⟩
      apply (adjoin_eq_top_iff_of_isAlgebraic halt).mp
      apply top_unique
      rw [← show adjoin K (Set.range (rootVar k n)) = ⊤ from
        adjoin_eq_top_of_adjoin_eq_top k (Cyclic.coordinateGenerate k n)]
      exact adjoin_le_iff.mpr (fun _ h => subset_adjoin _ _ (hs h))
  refine ⟨IsSplittingField.finiteDimensional _ p,
    IsGalois.of_separable_splitting_field (p := p) ?_⟩
  rw [← separable_map (algebraMap K (ratField k n)), hp, orbit_factor k m n hz]
  exact separable_prod_X_sub_C_iff.mpr (orbitInjective k m n hz)

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
