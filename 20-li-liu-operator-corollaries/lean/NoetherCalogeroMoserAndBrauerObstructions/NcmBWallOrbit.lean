import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallWang

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {G I : Type*}

/-- Selecting among a finite family pointwise still gives finite support,
even on an infinite set of variables. -/
theorem wang_select [Fintype G] (z : G → I →₀ ℤ) (r : I → G) :
    ∃ t : I →₀ ℤ, ∀ i, t i = z (r i) i := by
  classical
  refine ⟨Finsupp.onFinset (Finset.univ.biUnion fun g => (z g).support)
    (fun i => z (r i) i) ?_, fun _ => rfl⟩
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨r i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hi⟩

variable [Group G] [MulAction G I]

theorem wang_transporters (G I : Type*) [Group G] [MulAction G I] :
    ∃ r : I → G, ∀ (g : G) (i : I),
      ((g * r (g⁻¹ • i)) * (r i)⁻¹) • i = i := by
  let b (i : I) := (Quotient.mk (MulAction.orbitRel G I) i).out
  have hb (g : G) (i : I) : b (g • i) = b i :=
    congrArg Quotient.out (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g) (a := i))
  have h (i : I) : ∃ g : G, g • b i = i :=
    Quotient.eq.mp (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G I) i)).symm
  choose r hr using h
  refine ⟨r, fun g i => ?_⟩
  have hr' (i : I) : (r i)⁻¹ • i = b i := inv_smul_eq_iff.mpr (hr i).symm
  rw [mul_smul, hr', mul_smul, ← hb g⁻¹ i, hr, smul_inv_smul]

/-- A cocycle modulo two which vanishes at stabilizers comes from a
potential. All calculations on the orbits are integral. -/
theorem wang_orbit_potential [Fintype G] (z : G → I →₀ ℤ)
    (hz : ∀ (g : G) (i : I), g • i = i → z g i = 0)
    (he : ∀ (g h : G) (i : I), ∃ k : ℤ, z g i + z h (g⁻¹ • i) - z (g*h) i = k+k) :
    ∃ t : I →₀ ℤ, ∀ g : G, ∃ b : I →₀ ℤ, z g = t - g • t + (b+b) := by
  obtain ⟨r,hr⟩ := wang_transporters G I
  obtain ⟨t,ht⟩ := wang_select z r
  refine ⟨t, fun g => ?_⟩
  let b := Finsupp.mapRange (fun n : ℤ => n / 2) (by decide) (z g - (t - g • t))
  refine ⟨b, ?_⟩
  ext i
  let j := g⁻¹ • i
  let s := g * r j * (r i)⁻¹
  have hs : s • i = i := hr g i
  have hs' : s⁻¹ • i = i := inv_smul_eq_iff.mpr hs.symm
  have hs'' : s * r i = g * r j := inv_mul_cancel_right _ _
  obtain ⟨u,hu⟩ := he g (r j) i
  obtain ⟨v,hv⟩ := he s (r i) i
  rw [hz s i hs, hs', hs''] at hv
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.comapSMul_apply,
    b, Finsupp.mapRange_apply, ht]
  change z g i = z (r i) i - z (r j) j +
    ((z g i - (z (r i) i - z (r j) j)) / 2 + (z g i - (z (r i) i - z (r j) j)) / 2)
  change z g i + z (r j) j - z (g * r j) i = u+u at hu
  omega

end NoetherCalogeroMoserAndBrauerObstructions
