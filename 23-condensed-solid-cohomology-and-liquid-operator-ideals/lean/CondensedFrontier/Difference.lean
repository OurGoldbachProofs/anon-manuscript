import CondensedFrontier.Sequence

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

attribute [local instance] copies_limits copies_colimits power_add
variable {X Y : A} {p : ℕ}

def projection (i : ℕ) : powerFunctor ⟶ 𝟭 A where
  app X := coord X i
  naturality _ _ f := power_coord f i

def differenceMap (p : ℕ) : powerFunctor ⟶ powerFunctor where
  app X := assemble fun i => coord X i - p • coord X (i+1)
  naturality X Y f := by
    apply Pi.hom_ext
    intro i
    change _ ≫ coord Y i = _ ≫ coord Y i
    rw [Category.assoc,Category.assoc,assemble_coord,power_coord, ← Category.assoc,assemble_coord,Preadditive.sub_comp,
      Preadditive.nsmul_comp,Preadditive.comp_sub,Preadditive.comp_nsmul,power_coord,power_coord]

lemma difference_coord (X : A) (p i : ℕ) :
    (differenceMap p).app X ≫ coord X i = coord X i - p • coord X (i+1) :=
  assemble_coord _ _

lemma difference_iso (hp : 2 ≤ p) : IsIso ((differenceMap p).app (Adic p)) := by
  apply SolidDerivedAPI.iso_of_free_tests
  intro T
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun g : Fr T ⟶ series p => g ≫ (differenceMap p).app (Adic p))
  let a := projections (Fr T) (Adic p)
  rw [← Function.Bijective.of_comp_iff' a.bijective]
  have he : a ∘ (fun g : Fr T ⟶ series p => g ≫ (differenceMap p).app (Adic p)) =
      (fun b : ℕ → (Fr T ⟶ Adic p) => fun i => b i - p • b (i+1)) ∘ a := by
    funext g i
    change (_ ≫ _) ≫ coord _ i = g ≫ coord _ i - p • (g ≫ coord _ (i+1))
    rw [Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]
  rw [he]
  exact (Carry.adic_difference T p hp).comp a.bijective

/-- A split family in the kernel of the difference on a uniquely divisible source. -/
lemma compatible_source (hx : IsIso (p • 𝟙 X)) :
    ∃ u : X ⟶ productSpace X, u ≫ (projection 0).app X = 𝟙 X ∧
      u ≫ (differenceMap p).app X = 0 := by
  let v : ℕ → (X ⟶ X) := Nat.rec (𝟙 X) fun _ b => b ≫ inv (p • 𝟙 X)
  refine ⟨assemble v, assemble_coord v 0, ?_⟩
  apply Pi.hom_ext
  intro i
  change _ ≫ coord X i = _ ≫ coord X i
  rw [Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul,
    assemble_coord,assemble_coord,zero_comp,sub_eq_zero]
  have h : v (i+1) ≫ (p • 𝟙 X) = v i := by
    change (v i ≫ inv (p • 𝟙 X)) ≫ _ = _
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [Preadditive.comp_nsmul,Category.comp_id] at h
  exact h.symm

/-- An exact endofunctor detects orthogonality by a natural operator.
No exchange of infinite products with Ext is assumed. -/
lemma detection (F : A ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (τ : F ⟶ F) (π : F ⟶ 𝟭 A)
    (u : X ⟶ F.obj X) (hu : u ≫ π.app X = 𝟙 X) (hz : u ≫ τ.app X = 0)
    (hi : IsIso (τ.app Y)) : NullExt X Y := by
  intro n
  have kill (e : Ext.{0} X Y n) : e = 0 := by
    let a := (Ext.mk₀ u).comp (e.mapExactFunctor F) (zero_add n)
    have ha : a.comp (Ext.mk₀ (τ.app Y)) (add_zero n) = 0 := by
      unfold a
      rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega : 0+n+0 = n),
        Ext.mapExactFunctor_comp_mk₀_natTransApp,
        ← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by omega : 0+0+n = n),
        Ext.mk₀_comp_mk₀,hz,Ext.mk₀_zero,Ext.zero_comp]
    have hv : a = 0 := by
      apply (extTargetIso X (asIso (τ.app Y)) n).injective
      rw [map_zero]
      exact ha
    have hb : a.comp (Ext.mk₀ (π.app Y)) (add_zero n) = e := by
      unfold a
      rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega : 0+n+0 = n),
        Ext.mapExactFunctor_comp_mk₀_natTransApp,
        ← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by omega : 0+0+n = n),
        Ext.mk₀_comp_mk₀,hu,Ext.mk₀_id_comp,Ext.id_mapExactFunctor]
    rw [← hb,hv,Ext.zero_comp]
  exact ⟨fun a b => (kill a).trans (kill b).symm⟩

theorem complete_orthogonal (hp : 2 ≤ p) (hx : IsIso (p • 𝟙 X)) :
    NullExt X (Adic p) := by
  obtain ⟨u,hu,hz⟩ := compatible_source hx
  exact detection powerFunctor (differenceMap p) (projection 0) u hu hz (difference_iso hp)

end CondensedFrontier
