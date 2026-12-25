import CondensedDeepExt.HomOrthogonal

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

section General
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
variable {X Y Z M : C} {S : ShortComplex C}

/-- Transport the second variable in the small Ext groups. -/
def extTargetIso (X : C) (e : Y ≅ Z) (n : ℕ) :
    Ext.{0} X Y n ≃+ Ext.{0} X Z n where
  toFun := (Ext.mk₀ e.hom).postcomp X (add_zero n)
  invFun := (Ext.mk₀ e.inv).postcomp X (add_zero n)
  left_inv x := by
    change (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = x
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega : n + 0 + 0 = n),
      Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  right_inv x := by
    change (x.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = x
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega : n + 0 + 0 = n),
      Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  map_add' := map_add ((Ext.mk₀ e.hom).postcomp X (add_zero n))

def extSourceIso (Z : C) (e : X ≅ Y) (n : ℕ) :
    Ext.{0} X Z n ≃+ Ext.{0} Y Z n where
  toFun := (Ext.mk₀ e.inv).precomp Z (zero_add n)
  invFun := (Ext.mk₀ e.hom).precomp Z (zero_add n)
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = x
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by omega : 0 + 0 + n = n),
      Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by omega : 0 + 0 + n = n),
      Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
  map_add' := map_add ((Ext.mk₀ e.inv).precomp Z (zero_add n))

def restrictExt (hS : S.ShortExact) (h : ∀ n, Subsingleton (Ext.{0} S.X₃ M n))
    (n : ℕ) : Ext.{0} S.X₂ M n ≃+ Ext.{0} S.X₁ M n := by
  refine AddEquiv.ofBijective ((Ext.mk₀ S.f).precomp M (zero_add n)) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₂ hS M x hx
    rw [← hy, (h n).elim y 0, Ext.comp_zero]
  · intro x
    exact Ext.contravariant_sequence_exact₁ hS M x (show 1+n = 1+n from rfl) ((h _).elim _ _)

def connectExt (hS : S.ShortExact) (h : ∀ n, Subsingleton (Ext.{0} M S.X₂ n))
    (n : ℕ) : Ext.{0} M S.X₃ n ≃+ Ext.{0} M S.X₁ (n+1) := by
  refine AddEquiv.ofBijective (hS.extClass.postcomp M (show n+1 = n+1 from rfl)) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ M hS x (show n+1 = n+1 from rfl) hx
    rw [← hy, (h n).elim y 0, Ext.zero_comp]
  · intro x
    exact Ext.covariant_sequence_exact₁ M hS x ((h _).elim _ _) rfl

end General

def unitDiscrete : 𝟙_ LightCondAb ≅ disc ℤ :=
  DerivedCondensed.Examples.tensorUnitIsoLocallyConstantInt

def unitPoint : 𝟙_ LightCondAb ≅ Fr Point := Functor.Monoidal.εIso freeProfinite

def pointHom (M : LightCondAb) : (𝟙_ LightCondAb ⟶ M) ≃+ (Fr Point ⟶ M) :=
  (Ext.addEquiv₀.symm.trans (extSourceIso M unitPoint 0)).trans Ext.addEquiv₀

variable {w : ℕ → ℕ}

def profiniteRestriction (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Ext.{0} ProfiniteIntegers (Completion w) n ≃+ Ext.{0} (𝟙_ LightCondAb) (Completion w) n :=
  restrictExt (diagonal_sequence factorial_lower) (quotient_completion_orthogonal hw) n

def profiniteHom (hw : ∀ i, 2 ≤ w i) :
    (ProfiniteIntegers ⟶ Completion w) ≃+ (Fr Point ⟶ Completion w) :=
  ((Ext.addEquiv₀.symm.trans (profiniteRestriction hw 0)).trans Ext.addEquiv₀).trans (pointHom _)

def profiniteEnd : (ProfiniteIntegers ⟶ ProfiniteIntegers) ≃+ (Fr Point ⟶ ProfiniteIntegers) :=
  profiniteHom factorial_lower

theorem profiniteExt (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} ProfiniteIntegers (Completion w) (n+1)) := by
  have := unit_projective
  have := Ext.subsingleton_of_projective.{0} (𝟙_ LightCondAb) (Completion w) n
  exact (profiniteRestriction hw (n+1)).toEquiv.subsingleton

theorem profiniteSelfExt (n : ℕ) :
    Subsingleton (Ext.{0} ProfiniteIntegers ProfiniteIntegers (n+1)) :=
  profiniteExt factorial_lower n

def quotientShift (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Ext.{0} AdelicQuotient (Circle w) n ≃+ Ext.{0} AdelicQuotient (disc ℤ) (n+1) :=
  (connectExt (diagonal_sequence hw) (quotient_completion_orthogonal hw) n).trans
    (extTargetIso _ unitDiscrete _)

def quotientHom (hw : ∀ i, 2 ≤ w i) : (AdelicQuotient ⟶ Circle w) ≃+ ℚ :=
  (Ext.addEquiv₀.symm.trans (quotientShift hw 0)).trans ext_adelic_quotient

theorem quotientExt (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient (Circle w) (n+1)) := by
  have := presented_ext_high (tower_mono factorial_lower) (disc_solid ℤ) n
  exact (quotientShift hw (n+1)).toEquiv.subsingleton

theorem quotientSelfExt (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient AdelicQuotient (n+1)) :=
  quotientExt factorial_lower n

end CondensedDeepExt
