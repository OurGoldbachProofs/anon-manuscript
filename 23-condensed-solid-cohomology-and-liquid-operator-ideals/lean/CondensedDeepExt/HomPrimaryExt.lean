import CondensedDeepExt.HomPrimary

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p : ℕ} {M : LightCondAb}

theorem primary_high (hp : 2 ≤ p) (M : LightCondAb) (n : ℕ) :
    Subsingleton (Ext.{0} (disc (Primary p)) M (n+2)) := by
  have := integer_sum_projective
  have h (e : Ext.{0} (disc (Primary p)) M (n+2)) : e = 0 := by
    obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₃ (primary_sequence hp) M e
      ((Ext.subsingleton_of_projective integerSum M (n+1)).elim _ _) (by omega : 1+(n+1) = n+2)
    rw [← hx, (Ext.subsingleton_of_projective integerSum M n).elim x 0, Ext.comp_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def primaryClass (hp : 2 ≤ p) (M : LightCondAb) :
    (integerSum ⟶ M) →+ Ext.{0} (disc (Primary p)) M 1 :=
  ((primary_sequence hp).extClass.precomp M (show 1+0 = 1 from rfl)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom

lemma primary_onto (hp : 2 ≤ p) (M : LightCondAb) :
    Function.Surjective (primaryClass hp M) := by
  have := integer_sum_projective
  intro x
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (primary_sequence hp) M x
    ((Ext.subsingleton_of_projective integerSum M 0).elim _ _) (show 1 + 0 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  exact ⟨f,hu⟩

lemma primary_ker (hp : 2 ≤ p) (f : integerSum ⟶ M) :
    primaryClass hp M f = 0 ↔ ∃ g, (primarySequence hp).f ≫ g = f := by
  change (primary_sequence hp).extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ (primary_sequence hp) M
      (Ext.mk₀ f) (add_zero 1) h
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    rw [Ext.mk₀_comp_mk₀] at hu
    exact ⟨g,(Ext.mk₀_bijective _ _).injective hu⟩
  · rintro ⟨g,rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact (primary_sequence hp).extClass_comp_assoc (Ext.mk₀ g)

def packedMap : (integerSum ⟶ 𝟙_ LightCondAb) ≃+ (Fr Point ⟶ ProdZ) :=
  (telescopeCoordinates (𝟙_ LightCondAb)).trans {
    toFun := packCoordinates
    invFun := fun u i => u ≫ prodπ i
    left_inv := fun x => funext (packed x)
    right_inv := unpack
    map_add' := by
      intro x y
      apply Pi.hom_ext
      intro i
      change _ ≫ prodπ i = _ ≫ prodπ i
      rw [Preadditive.add_comp, packed, packed, packed]
      rfl }

lemma packed_proj (f : integerSum ⟶ 𝟙_ LightCondAb) (i : ℕ) :
    packedMap f ≫ prodπ i = telescopeCoordinates _ f i := packed _ i

lemma packed_radix (hp : 2 ≤ p) (f : integerSum ⟶ 𝟙_ LightCondAb) :
    packedMap ((primarySequence hp).f ≫ f) = packedMap f ≫ radix (fixedBase p) := by
  apply Pi.hom_ext
  intro i
  change _ ≫ prodπ i = _ ≫ prodπ i
  rw [packed_proj, Category.assoc, radix, Category.assoc, tower_proj, Preadditive.comp_sub,
    Preadditive.comp_nsmul, right_succ, Preadditive.comp_sub, Preadditive.comp_nsmul, packed_proj]
  cases i with
  | zero => rw [right_zero, comp_zero, primary_delta_zero]
  | succ i => rw [right_succ, packed_proj, primary_delta_step]

def toAdicPoint (p : ℕ) : (integerSum ⟶ 𝟙_ LightCondAb) →+ Points (Adic p) :=
  AddMonoidHom.mk' (fun f => packedMap f ≫ cokernel.π (radix (fixedBase p))) (by
    intro x y; rw [map_add, Preadditive.add_comp])

lemma adic_point_onto (p : ℕ) : Function.Surjective (toAdicPoint p) := by
  intro x
  have := point_projective
  obtain ⟨g,hg⟩ := packedMap.surjective (Projective.factorThru x (cokernel.π (radix (fixedBase p))))
  refine ⟨g, ?_⟩
  change packedMap g ≫ _ = _
  rw [hg, Projective.factorThru_comp]

lemma adic_point_ker (hp : 2 ≤ p) (f : integerSum ⟶ 𝟙_ LightCondAb) :
    primaryClass hp _ f = 0 ↔ toAdicPoint p f = 0 := by
  rw [primary_ker]
  change _ ↔ packedMap f ≫ cokernel.π (radix (fixedBase p)) = 0
  constructor
  · rintro ⟨g,rfl⟩
    rw [packed_radix, Category.assoc, cokernel.condition, comp_zero]
  · intro h
    have := radix_mono (w := fixedBase p) (fun _ => hp)
    obtain ⟨g,hg⟩ := packedMap.surjective (Abelian.monoLift _ _ h)
    refine ⟨g,packedMap.injective ?_⟩
    rw [packed_radix, hg, Abelian.monoLift_comp]

def primaryInteger (hp : 2 ≤ p) :
    Ext.{0} (disc (Primary p)) (disc ℤ) 1 ≃+ Points (Adic p) :=
  (extTargetIso _ unitDiscrete.symm 1).trans
    (sameCokernel _ _ (primary_onto hp _) (adic_point_onto _) (adic_point_ker hp))

end CondensedDeepExt
