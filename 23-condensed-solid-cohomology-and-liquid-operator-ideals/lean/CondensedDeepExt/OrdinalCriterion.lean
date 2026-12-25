import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
An obstruction to vanishing in the first right derived functor of a right
adjoint. An extension by the left adjoint of a projective must split if
this derived object vanishes. We prove this directly on a resolution.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Category
namespace CondensedDeepExt.OrdinalTower

variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [HasInjectiveResolutions C]
  {F : C ⥤ D} [F.Additive] {G : D ⥤ C}

lemma lift_cycle (adj : G ⊣ F) {P : D} [Projective P] {X : C} (I : InjectiveResolution X)
    (hz : IsZero ((F.rightDerived 1).obj X))
    (u : G.obj P ⟶ I.cocomplex.X 1) (hu : u ≫ I.cocomplex.d 1 2 = 0) :
    ∃ v : G.obj P ⟶ I.cocomplex.X 0, v ≫ I.cocomplex.d 0 1 = u := by
  let K := (F.mapHomologicalComplex _).obj I.cocomplex
  have hK : K.ExactAt 1 := (K.exactAt_iff_isZero_homology _).mpr
    ((I.isoRightDerivedObj F 1).isZero_iff.mp hz)
  have he := (K.exactAt_iff' 0 1 2 (by simp) (by simp)).mp hK
  have hu' : adj.homEquiv _ _ u ≫ (K.sc' 0 1 2).g = 0 := by
    change adj.homEquiv _ _ u ≫ F.map (I.cocomplex.d 1 2) = 0
    rw [← adj.homEquiv_naturality_right, hu, Adjunction.homEquiv_unit]
    simp
  let w := he.liftFromProjective (adj.homEquiv _ _ u) hu'
  refine ⟨(adj.homEquiv _ _).symm w, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact he.liftFromProjective_comp _ hu'

theorem splitting_of_zero (adj : G ⊣ F) {P : D} [Projective P]
    {S : ShortComplex C} (hS : S.ShortExact) (e : G.obj P ≅ S.X₃)
    (hz : IsZero ((F.rightDerived 1).obj S.X₁)) : Nonempty S.Splitting := by
  let I := injectiveResolution S.X₁
  have hf := hS.mono_f
  have hg := hS.epi_g
  let j : S.X₁ ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hj : Mono j := inferInstanceAs (Mono (I.ι.f 0))
  let t := Injective.factorThru j S.f
  have ht : S.f ≫ t = j := Injective.comp_factorThru j S.f
  have htd : S.f ≫ t ≫ I.cocomplex.d 0 1 = 0 := by
    rw [← assoc, ht]
    exact I.ι_f_zero_comp_complex_d
  let u := hS.exact.desc _ htd
  have hu : S.g ≫ u = t ≫ I.cocomplex.d 0 1 := hS.exact.g_desc _ htd
  have hud : u ≫ I.cocomplex.d 1 2 = 0 := by
    rw [← cancel_epi S.g, ← assoc, hu, assoc, HomologicalComplex.d_comp_d, comp_zero, comp_zero]
  obtain ⟨v, hv⟩ := lift_cycle adj I hz (e.hom ≫ u) (by rw [assoc, hud, comp_zero])
  have hk : (t - S.g ≫ e.inv ≫ v) ≫ I.cocomplex.d 0 1 = 0 := by
    rw [sub_comp, assoc, assoc, hv, e.inv_hom_id_assoc, hu, sub_self]
  let r : S.X₂ ⟶ S.X₁ := I.exact₀.lift _ hk
  have hr : r ≫ j = t - S.g ≫ e.inv ≫ v := I.exact₀.lift_f _ hk
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r ?_ hS.epi_g⟩
  rw [← cancel_mono j, assoc, hr, comp_sub, ht, S.zero_assoc, zero_comp, sub_zero, id_comp]

end CondensedDeepExt.OrdinalTower
