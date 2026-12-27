import K3TranscendentalBrauerAndZeroCycles.ArtinCharacter
import K3TranscendentalBrauerAndZeroCycles.InertValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Family

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ)

theorem residue_irreducible (j : Branch ℓ) :
    Irreducible ((X : (ZMod D.r)[X])^ℓ - C (mark D j : ZMod D.r)) := by
  apply irreducible_X_pow_sub_C_of_prime (Fact.out : ℓ.Prime)
  intro x hx
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : ℓ.Prime).ne_zero] at hx
    exact mark_unit D j hx.symm
  have hm : character D (mark D j) = 1 := by simpa using mark_pow D j 1
  rw [← hx, character_pow D hn,nsmul_eq_mul,ZMod.natCast_self,zero_mul] at hm
  exact zero_ne_one hm

theorem roots_at_conductor : (primitiveRoots ℓ ℚ_[D.r]).Nonempty := by
  have hl : ℓ.Prime := Fact.out
  let a := base D
  let u := (a.val : ℤ_[D.r])
  have ha : PadicInt.toZMod u = a := by simp [u]
  have hr : (ℓ : ZMod D.r) ≠ 0 := by
    have ht : ℓ ∣ D.r - 1 := dvd_trans (dvd_mul_left _ _) D.hrank
    have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt D.hr.one_lt) ht
    intro e
    have hh := Nat.le_of_dvd hl.pos ((ZMod.natCast_eq_zero_iff ..).mp e)
    exact (Nat.sub_lt D.hr.pos Nat.one_pos).not_ge (hh.trans hlt)
  let f : ℤ_[D.r][X] := X^ℓ-1
  have h₁ : ‖aeval u (derivative f)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra h
    apply mul_ne_zero hr (pow_ne_zero (ℓ-1) ((base_primitive D).ne_zero hl.ne_zero))
    simpa [f,derivative_pow,ha,a] using residue_zero.mpr h
  have he : PadicInt.toZMod (aeval u f) = 0 := by
    simp [f,ha,a,(base_primitive D).pow_eq_one]
  obtain ⟨z,hz,hzu,_⟩ := hensels_lemma (F := f) (a := u) (by
    rw [h₁,one_pow]
    exact PadicInt.not_isUnit_iff.mp (residue_zero.mp he))
  rw [h₁,← PadicInt.not_isUnit_iff,← residue_zero,map_sub,ha,sub_eq_zero] at hzu
  have hne : z ≠ 1 := by
    intro h
    exact (base_primitive D).ne_one hl.one_lt (hzu.symm.trans (by rw [h,map_one]))
  have hh : z^ℓ = 1 := by simpa [f,sub_eq_zero] using hz
  have hpr := IsPrimitiveRoot.orderOf z
  rw [orderOf_eq_prime hh hne] at hpr
  exact ⟨_,(mem_primitiveRoots hl.pos).mpr
    (hpr.map_of_injective (IsFractionRing.injective ℤ_[D.r] ℚ_[D.r]))⟩

def modulus (j : Branch ℓ) : ℚ_[D.r][X] := X^ℓ-C (mark D j : ℚ_[D.r])

theorem modulus_irreducible (j : Branch ℓ) : Irreducible (modulus D j) := by
  let f : ℤ_[D.r][X] := X^ℓ-C (mark D j : ℤ_[D.r])
  have hm : f.Monic := monic_X_pow_sub_C _ (Fact.out : ℓ.Prime).ne_zero
  have hi : Irreducible (f.map PadicInt.toZMod) := by
    simpa [f] using residue_irreducible D j
  have hf := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[D.r])).mp
    (Monic.irreducible_of_irreducible_map _ _ hm hi)
  simpa [f,modulus] using hf

instance irr (j : Branch ℓ) : Fact (Irreducible (modulus D j)) :=
  ⟨modulus_irreducible D j⟩

abbrev Extension (j : Branch ℓ) := AdjoinRoot (modulus D j)

def basis (j : Branch ℓ) : PowerBasis ℚ_[D.r] (Extension D j) :=
  AdjoinRoot.powerBasis (modulus_irreducible D j).ne_zero

theorem extension_dim (j : Branch ℓ) :
    Module.finrank ℚ_[D.r] (Extension D j) = ℓ := by
  rw [(basis D j).finrank,basis,AdjoinRoot.powerBasis_dim,modulus,natDegree_X_pow_sub_C]

theorem cyclic (j : Branch ℓ) :
    IsGalois ℚ_[D.r] (Extension D j) ∧
    IsCyclic (Extension D j ≃ₐ[ℚ_[D.r]] Extension D j) := by
  have hζ := roots_at_conductor D
  have H : Irreducible ((X : ℚ_[D.r][X])^ℓ-C (mark D j : ℚ_[D.r])) := modulus_irreducible D j
  let _ : IsSplittingField ℚ_[D.r] (Extension D j) (X^ℓ-C (mark D j : ℚ_[D.r])) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ H
  exact ⟨isGalois_of_isSplittingField_X_pow_sub_C hζ H _,
    isCyclic_of_isSplittingField_X_pow_sub_C hζ H _⟩

theorem norm_at_conductor (j : Branch ℓ) (k : ℕ) :
    (∃ x : Extension D j, Algebra.norm ℚ_[D.r] x = (D.r : ℚ_[D.r])^k) ↔ ℓ ∣ k := by
  let _ := (basis D j).finite
  constructor
  · rintro ⟨x,hx⟩
    let f : ℤ_[D.r][X] := X^ℓ-C (mark D j : ℤ_[D.r])
    have hm : f.Monic := monic_X_pow_sub_C _ (Fact.out : ℓ.Prime).ne_zero
    have hi : Irreducible (f.map PadicInt.toZMod) := by
      simpa [f] using residue_irreducible D j
    have hf : f.map (algebraMap ℤ_[D.r] ℚ_[D.r]) = minpoly ℚ_[D.r] (basis D j).gen := by
      have hn := (modulus_irreducible D j).ne_zero
      have hmo : (modulus D j).Monic := monic_X_pow_sub_C _ (Fact.out : ℓ.Prime).ne_zero
      rw [basis,AdjoinRoot.powerBasis_gen,AdjoinRoot.minpoly_root hn,hmo.leadingCoeff,
        inv_one,map_one,mul_one]
      simp [modulus,f]
    have hv := Norms.inert_valuation (basis D j) hm hi hf x
    rw [hx,Padic.valuation_pow,Padic.valuation_p,mul_one,Int.natCast_dvd_natCast] at hv
    exact (show f.natDegree = ℓ from natDegree_X_pow_sub_C _) ▸ hv
  · rintro ⟨u,rfl⟩
    refine ⟨algebraMap ℚ_[D.r] (Extension D j) ((D.r : ℚ_[D.r])^u),?_⟩
    rw [Algebra.norm_algebraMap,extension_dim,← pow_mul,mul_comm]

end Family
end K3TranscendentalBrauerAndZeroCycles
end
