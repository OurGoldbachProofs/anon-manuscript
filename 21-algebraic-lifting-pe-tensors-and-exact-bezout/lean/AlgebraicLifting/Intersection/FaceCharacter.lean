import AlgebraicLifting.Intersection.FaceLeading

/-! # Extending residues to a multiplicative character

Only the restriction to valuation-ring units is prescribed. The extension
is multiplicative, so it separates the coordinates of a torus monomial. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open IsLocalRing

variable {F D : Type} [Field F] [Field D] [IsAlgClosed D]

theorem injective_units (D : Type) [Field D] [IsAlgClosed D] :
    Module.Injective ℤ (Additive Dˣ) := by
  have hs : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective (fun x : Additive Dˣ => n • x) := by
    intro n hn a
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : D) (Nat.pos_of_ne_zero hn)
    have hb0 : b ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at hb
      exact a.toMul.ne_zero hb.symm
    refine ⟨Additive.ofMul (Units.mk0 b hb0), Additive.toMul.injective ?_⟩
    rw [toMul_nsmul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hb
  let _ := divisibleByOfSMulRightSurj _ _ hs
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Dˣ)
  exact (Module.Baer.of_divisible (Additive Dˣ)).injective

theorem extend_character {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Injective f) (g : G →* Dˣ) :
    ∃ h : H →* Dˣ, ∀ x, h (f x) = g x := by
  have _ := injective_units D
  let φ := (MonoidHom.toAdditive f).toIntLinearMap
  let ψ := (MonoidHom.toAdditive g).toIntLinearMap
  have hi : Function.Injective φ := fun _ _ he => Additive.toMul.injective
    (hf (congrArg Additive.toMul he))
  obtain ⟨h,hh⟩ := Module.Injective.out φ hi ψ
  exact ⟨MonoidHom.toAdditive.symm h.toAddMonoidHom,
    fun x => congrArg Additive.toMul (hh (Additive.ofMul x))⟩

theorem residue_character (A : ValuationSubring F) (D : Type) [Field D] [IsAlgClosed D]
    [Algebra (ResidueField A) D] :
    ∃ χ : F →*₀ D, ∀ x : A, A.valuation (x : F) = 1 →
      χ (x : F) = algebraMap (ResidueField A) D (residue A x) := by
  classical
  let f := Units.map A.subtype.toMonoidHom
  let g := Units.map ((algebraMap (ResidueField A) D).comp (residue A)).toMonoidHom
  have hf : Function.Injective f := Units.map_injective (fun _ _ h => Subtype.ext h)
  obtain ⟨h,hh⟩ := extend_character f hf g
  let χ := (WithZero.lift' ((Units.coeHom D).comp h)).comp
    (WithZero.withZeroUnitsEquiv (G := F)).symm.toMonoidWithZeroHom
  have hχ (u : Fˣ) : χ (u : F) = (h u : D) := by
    change WithZero.lift' ((Units.coeHom D).comp h) (WithZero.withZeroUnitsEquiv.symm ↑u) = _
    rw [WithZero.withZeroUnitsEquiv_symm_apply_coe, WithZero.lift'_coe]
    rfl
  refine ⟨χ, fun x hx => ?_⟩
  let u := ((A.valuation_eq_one_iff x).mpr hx).unit
  exact (hχ (f u)).trans (congrArg Units.val (hh u))

end AlgebraicLifting.Intersection
