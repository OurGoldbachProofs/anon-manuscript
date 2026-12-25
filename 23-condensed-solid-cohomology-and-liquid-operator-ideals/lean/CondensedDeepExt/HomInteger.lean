import CondensedDeepExt.HomTelescope

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

/-- The transpose of the discrete telescope on the unit is the
carry operator on the product. -/
def packCoordinates (y : ℕ → (Fr Point ⟶ 𝟙_ LightCondAb)) : Fr Point ⟶ ProdZ :=
  Pi.lift (f := fun _ : ℕ => 𝟙_ LightCondAb) y

lemma packed (y : ℕ → (Fr Point ⟶ 𝟙_ LightCondAb)) (i : ℕ) :
    packCoordinates y ≫ prodπ i = y i := Pi.lift_comp_π y i

lemma packed_delta (y : ℕ → (Fr Point ⟶ 𝟙_ LightCondAb)) (i : ℕ) :
    (packCoordinates y ≫ tower factorialBase) ≫ prodπ i = y i - factorialBase i • y (i+1) := by
  rw [Category.assoc, tower_proj, Preadditive.comp_sub, Preadditive.comp_nsmul, packed, packed]

def toQuotientPoint : (ℕ → (Fr Point ⟶ 𝟙_ LightCondAb)) →+ (Fr Point ⟶ AdelicQuotient) :=
  AddMonoidHom.mk' (fun y => packCoordinates y ≫ cokernel.π (tower factorialBase)) (by
    intro x y
    have he : packCoordinates (x+y) = packCoordinates x + packCoordinates y := by
      apply Pi.hom_ext
      intro i
      change _ ≫ prodπ i = _ ≫ prodπ i
      rw [Preadditive.add_comp, packed, packed, packed]
      rfl
    rw [he, Preadditive.add_comp])

lemma unpack (u : Fr Point ⟶ ProdZ) : packCoordinates (fun i => u ≫ prodπ i) = u := by
  apply Pi.hom_ext
  intro i
  exact packed _ i

lemma quotient_point_onto : Function.Surjective toQuotientPoint := by
  intro x
  have := point_projective
  let g := Projective.factorThru x (cokernel.π (tower factorialBase))
  refine ⟨fun i => g ≫ prodπ i,?_⟩
  change packCoordinates _ ≫ _ = x
  rw [unpack, Projective.factorThru_comp]

lemma quotient_point_ker (x : ℕ → (Fr Point ⟶ 𝟙_ LightCondAb)) :
    telescopeClass _ x = 0 ↔ toQuotientPoint x = 0 := by
  rw [telescope_ker]
  change _ ↔ packCoordinates x ≫ cokernel.π (tower factorialBase) = 0
  constructor
  · rintro ⟨y, hy⟩
    have he : packCoordinates y ≫ tower factorialBase = packCoordinates x := by
      apply Pi.hom_ext
      intro i
      change _ ≫ prodπ i = _ ≫ prodπ i
      rw [packed_delta, packed, hy]
    rw [← he, Category.assoc, cokernel.condition, comp_zero]
  · intro h
    have := tower_mono factorial_lower
    let y := Abelian.monoLift (tower factorialBase) (packCoordinates x) h
    refine ⟨fun i => y ≫ prodπ i, fun i => ?_⟩
    rw [← packed_delta (fun i => y ≫ prodπ i), unpack, Abelian.monoLift_comp, packed]

def sameCokernel {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ x, f x = 0 ↔ g x = 0) : B ≃+ C :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq
      (show f.ker = g.ker by ext x; exact he x)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))

def rationalUnit : Ext.{0} (disc ℚ) (𝟙_ LightCondAb) 1 ≃+ (Fr Point ⟶ AdelicQuotient) :=
  sameCokernel _ _ (telescope_onto _) quotient_point_onto quotient_point_ker

def rationalInteger : Ext.{0} (disc ℚ) (disc ℤ) 1 ≃+ (Fr Point ⟶ AdelicQuotient) :=
  (extTargetIso _ unitDiscrete.symm 1).trans rationalUnit

theorem rational_integer_hom : Subsingleton (disc ℚ ⟶ disc ℤ) := by
  apply rational_hom_zero
  intro y hy i
  apply (readLC Point).injective
  apply LocallyConstant.ext
  intro t
  rw [map_zero (readLC Point (A := ℤ))]
  apply integer_descent factorialBase factorial_lower (fun j => readLC Point (y j) t) _ i
  intro j
  rw [hy j, map_nsmul (readLC Point (A := ℤ)), LocallyConstant.smul_apply]

def pointDiscrete (A : Type) [AddCommGroup A] : (Fr Point ⟶ disc A) ≃+ A :=
  (readLC Point).trans {
    toFun := fun f => f PUnit.unit
    invFun := LocallyConstant.const Point
    left_inv := fun f => LocallyConstant.ext fun i => congrArg f (Subsingleton.elim _ i)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

def integerHom (M : LightCondAb) : (disc ℤ ⟶ M) ≃+ (Fr Point ⟶ M) := pointSections M

theorem integerExt (M : LightCondAb) (n : ℕ) :
    Subsingleton (Ext.{0} (disc ℤ) M (n+1)) := by
  have := integer_projective
  exact Ext.subsingleton_of_projective _ _ _

end CondensedDeepExt
