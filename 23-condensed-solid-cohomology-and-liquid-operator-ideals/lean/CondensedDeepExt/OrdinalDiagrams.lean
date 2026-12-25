import CondensedDeepExt.OrdinalCriterion
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
For a small category J, the category of J-shaped diagrams of abelian groups
has enough injectives. We use products of right adjoints of evaluation.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CondensedDeepExt.OrdinalTower

universe u
variable {J : Type u} [SmallCategory J]

lemma diagram_injectives : EnoughInjectives (J ⥤ AddCommGrpCat.{u}) where
  presentation X := by
    let D (j : J) := Injective.under (X.obj j)
    let adj (j : J) := evaluationAdjunctionLeft AddCommGrpCat.{u} j
    let B (j : J) := (evaluationRightAdjoint AddCommGrpCat.{u} j).obj (D j)
    have hB (j : J) : Injective (B j) := (adj j).map_injective _ (by
      exact inferInstanceAs (Injective (Injective.under (X.obj j))))
    let t (j : J) : X ⟶ B j := (adj j).homEquiv X _ (Injective.ι (X.obj j))
    refine ⟨{ J := ∏ᶜ B, f := Pi.lift t, mono := ?_ }⟩
    constructor
    intro Y g h he
    apply NatTrans.ext
    funext j
    have h' : g ≫ t j = h ≫ t j := by
      have e := congrArg (fun f => f ≫ Pi.π B j) he
      simpa only [Category.assoc, Pi.lift_comp_π] using e
    have e := congrArg ((adj j).homEquiv Y (D j)).symm h'
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm] at e
    dsimp only [t] at e
    rw [Equiv.symm_apply_apply] at e
    exact (cancel_mono (Injective.ι (X.obj j))).mp e

lemma diagram_additive : (lim : (J ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

lemma diagram_exact (S : ShortComplex (J ⥤ AddCommGrpCat.{u}))
    (h : ∀ j : J, (S.map ((evaluation _ _).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  exact fun j => (S.mapHomologyIso ((evaluation _ _).obj j)).isZero_iff.mp
    (ShortComplex.exact_iff_isZero_homology _ |>.mp (h j))

lemma integers_projective : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors {E X} f e he := by
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).mp he
      (X.uliftZMultiplesAddEquiv f)
    refine ⟨E.uliftZMultiplesAddEquiv.symm y, ?_⟩
    apply X.uliftZMultiplesAddEquiv.injective
    change e (E.uliftZMultiplesAddEquiv (E.uliftZMultiplesAddEquiv.symm y)) = _
    rw [AddEquiv.apply_symm_apply, hy]

end CondensedDeepExt.OrdinalTower
