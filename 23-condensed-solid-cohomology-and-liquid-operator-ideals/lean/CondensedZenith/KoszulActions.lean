import CondensedApex.Division

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb

variable {X : A} {p d : ℕ}

/-- Each finite residue detects only the action of a cyclic module.
This supplies commutation of arbitrary adic endomorphisms. -/
theorem coefficients_commute (hp : 2 ≤ p) (u v : Adic p ⟶ Adic p) :
    u ≫ v = v ≫ u := by
  apply reduction_ext (w := fixedBase p) (fun _ => hp)
  intro i
  let M := Level (fixedBase p) i
  let e : (Adic p ⟶ disc M) ≃+ M := hom_killed (level_annihilated p i)
  let a := e.symm 1
  have mult (f : Adic p ⟶ disc M) : ∃ k : ℤ, f = k • a := by
    obtain ⟨k,h⟩ := ZMod.intCast_surjective (e f)
    refine ⟨k,e.injective ?_⟩
    rw [map_zsmul,show e a = 1 from e.apply_symm_apply 1,zsmul_eq_mul,mul_one]
    exact h.symm
  obtain ⟨k,hk⟩ := mult (reduction (fixedBase p) i)
  obtain ⟨m,hm⟩ := mult (u ≫ a)
  obtain ⟨n,hn⟩ := mult (v ≫ a)
  rw [hk,Preadditive.comp_zsmul,Preadditive.comp_zsmul,Category.assoc,Category.assoc,
    hm,hn,Preadditive.comp_zsmul,Preadditive.comp_zsmul,hm,hn,smul_comm n m]

lemma right_natural (f : X ⟶ X) :
    shiftRight X ≫ powerFunctor.map f = powerFunctor.map f ≫ shiftRight X := by
  apply Pi.hom_ext
  rintro (_ | i)
  · change _ ≫ coord X 0 = _ ≫ coord X 0
    rw [Category.assoc,power_coord,← Category.assoc,shift_zero,zero_comp,Category.assoc,
      shift_zero,comp_zero]
  change _ ≫ coord X (i+1) = _ ≫ coord X (i+1)
  rw [Category.assoc,power_coord,← Category.assoc,shift_succ,Category.assoc,shift_succ,power_coord]

lemma left_natural (f : X ⟶ X) :
    shiftLeft X ≫ powerFunctor.map f = powerFunctor.map f ≫ shiftLeft X := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord X i = _ ≫ coord X i
  rw [Category.assoc,power_coord,← Category.assoc,shiftLeft,assemble_coord,
    Category.assoc,assemble_coord,power_coord]

lemma shift_natural (f : X ⟶ X) (d : ℕ) :
    shiftIter X d ≫ powerFunctor.map f = powerFunctor.map f ≫ shiftIter X d := by
  induction d with
  | zero => erw [shiftIter,Category.id_comp]
  | succ d ih =>
    rw [shiftIter,Category.assoc,right_natural,← Category.assoc,ih,Category.assoc]

lemma drop_natural (f : X ⟶ X) (d : ℕ) :
    CondensedApex.Division.drop X d ≫ powerFunctor.map f = powerFunctor.map f ≫ CondensedApex.Division.drop X d := by
  induction d with
  | zero => erw [CondensedApex.Division.drop,Category.id_comp]
  | succ d ih =>
    rw [CondensedApex.Division.drop,Category.assoc,ih,← Category.assoc,left_natural,Category.assoc]

lemma lower_natural {g : Fin d → (X ⟶ X)} {f : X ⟶ X}
    (h : ∀ i, g i ≫ f = f ≫ g i) :
    lowerTerms g ≫ powerFunctor.map f = powerFunctor.map f ≫ lowerTerms g := by
  rw [lowerTerms,Preadditive.sum_comp,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc,shift_natural,← Category.assoc,← powerFunctor.map_comp,h,
    powerFunctor.map_comp,Category.assoc]

lemma distinguished_natural (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p))
    (u : Adic p ⟶ Adic p) :
    powerFunctor.map u ≫ distinguished g = distinguished g ≫ powerFunctor.map u := by
  rw [distinguished,Preadditive.add_comp,Preadditive.comp_add,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,shift_natural,lower_natural (fun i => coefficients_commute hp (g i) u)]

end CondensedZenith.Koszul
