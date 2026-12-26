import CondensedFrontier.Dual
import CondensedFrontier.Shift

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {X : A} {p : ℕ}

def onePointArrow : Fr Point ⟶ Z := dirac 0 ≫ prodπ 0

lemma onePoint_iso : IsIso onePointArrow := by
  let n := unitCoeffs Point unitPoint.inv PUnit.unit
  have he : n • onePointArrow = unitPoint.inv := by
    apply (unitCoeffs Point).injective
    rw [map_zsmul]
    apply LocallyConstant.ext
    intro t
    rw [LocallyConstant.smul_apply,onePointArrow,dirac_proj,ite_eq_left rfl,
      zsmul_eq_mul,mul_one,Subsingleton.elim t PUnit.unit,Int.cast_id]
  refine ⟨n • unitPoint.hom,?_,?_⟩
  · rw [Preadditive.comp_zsmul,← Preadditive.zsmul_comp,he,Iso.inv_hom_id]
  · rw [Preadditive.zsmul_comp,← Preadditive.comp_zsmul,he,Iso.hom_inv_id]

def atUnit : Fr Point ≅ Z := @asIso _ _ _ _ onePointArrow onePoint_iso

lemma dirac_single (i : ℕ) : atUnit.hom ≫ single Z i = dirac i := by
  apply Pi.hom_ext
  intro j
  change _ ≫ coord Z j = dirac i ≫ prodπ j
  rw [Category.assoc,single_coord]
  apply (unitCoeffs Point).injective
  apply LocallyConstant.ext
  intro t
  rw [dirac_proj]
  split
  · rw [Category.comp_id]
    exact (dirac_proj 0 0 t).trans (ite_eq_left rfl)
  · rw [comp_zero,map_zero (unitCoeffs Point)]; rfl

lemma summand_finite (i j : ℕ) :
    summand i ≫ finiteMap ℤ ≫ item (disc ℤ) j =
      if i = j then 𝟙 (disc ℤ) else 0 := by
  apply hom_ext_freeSections
  intro T u
  apply (readLC T).injective
  apply LocallyConstant.ext
  intro t
  rw [← Category.assoc,← Category.assoc,finite_eval]
  have he : readLC T (u ≫ summand i) t j = Finsupp.single i (readLC T u t) j := by
    unfold readLC
    erw [freeSectionEquiv_postcomp]
    rfl
  rw [he,Finsupp.single_apply]
  split
  · rw [Category.comp_id]
  · rw [comp_zero]; erw [map_zero]; rfl

def basis (i : ℕ) : Fr Point ⟶ integerSum :=
  atUnit.hom ≫ unitDiscrete.hom ≫ summand i

lemma basis_finite (i : ℕ) :
    basis i ≫ finiteUnit.hom ≫ includeSeq Z = dirac i := by
  rw [← dirac_single]
  unfold basis
  have h : Null.map unitDiscrete.inv ≫ includeSeq Z =
      includeSeq (disc ℤ) ≫ powerFunctor.map unitDiscrete.inv := include_natural _
  have e : finiteUnit.hom ≫ includeSeq Z =
      finiteMap ℤ ≫ includeSeq (disc ℤ) ≫ powerFunctor.map unitDiscrete.inv := by
    change (finiteMap ℤ ≫ Null.map unitDiscrete.inv) ≫ _ = _
    erw [Category.assoc,h]
  rw [e]
  apply Pi.hom_ext
  intro j
  change _ ≫ coord Z j = _ ≫ coord Z j
  simp only [Category.assoc,power_coord,single_coord]
  unfold includeSeq
  rw [← Category.assoc (assemble _) (coord _ j),assemble_coord,
      ← Category.assoc (finiteMap ℤ),← Category.assoc (summand i)]
  erw [summand_finite]
  split <;> simp

def observe (Y : A) : (integerSum ⟶ Y) ≃+ (ℕ → Points Y) :=
  let e := atUnit ≪≫ unitDiscrete
  let k : (disc ℤ ⟶ Y) ≃+ Points Y :=
    { toFun := fun f => e.hom ≫ f
      invFun := fun f => e.inv ≫ f
      left_inv := fun f => e.inv_hom_id_assoc f
      right_inv := fun f => e.hom_inv_id_assoc f
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  (sumHom Y).trans (AddEquiv.piCongrRight fun _ => k)

lemma observe_apply (f : integerSum ⟶ X) (i : ℕ) : observe X f i = basis i ≫ f := by
  change (atUnit.hom ≫ unitDiscrete.hom) ≫ sumHom X f i = _
  rw [sumHom_apply,basis,Category.assoc,Category.assoc,Category.assoc]

end CondensedFrontier
