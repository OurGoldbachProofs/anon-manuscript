import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! An explicit common-denominator lemma: a chain map zero in D is,
after precomposition with a quasi-isomorphism, a map through the fixed
contractible cocone of the identity on its target. -/

noncomputable section
open CategoryTheory Limits DerivedCategory CochainComplex HomComplex Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Roofs
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

section
variable [HasDerivedCategory C]

theorem refine_zero {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (h : Q.map f = 0) :
    ∃ (T : CochainComplex C ℤ) (s : T ⟶ X), IsIso (Q.map s) ∧
      Nonempty (Homotopy (s ≫ f) 0) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have h' : Qh.map (q.map f) = Qh.map 0 := by
    change (q ⋙ Qh).map f = _
    rw [← NatIso.naturality_2 (quotientCompQhIso C) f, h, zero_comp, comp_zero, Functor.map_zero]
  obtain ⟨T, s, hs, he⟩ :=
    (MorphismProperty.map_eq_iff_precomp Qh (HomotopyCategory.quasiIso C _) _ _).mp h'
  obtain ⟨T, rfl⟩ := HomotopyCategory.quotient_obj_surjective T
  obtain ⟨s, rfl⟩ := q.map_surjective s
  refine ⟨T, s, ?_, ?_⟩
  · have := (isIso_Qh_map_iff (q.map s)).mpr hs
    rw [← NatIso.naturality_1 (quotientCompQhIso C) s, Functor.comp_map]
    infer_instance
  · rw [← HomotopyCategory.quotient_map_eq_zero_iff]
    change q.map (s ≫ f) = 0
    rw [q.map_comp, he, comp_zero]

def disk (Y : CochainComplex C ℤ) := mappingCocone (𝟙 Y)
def out (Y : CochainComplex C ℤ) : disk Y ⟶ Y := mappingCocone.fst (𝟙 Y)

theorem out_zero (Y : CochainComplex C ℤ) : Q.map (out Y) = 0 := by
  have h := comp_distTriang_mor_zero₁₂ _
    (DerivedCategory.mappingCocone_triangle_distinguished (𝟙 Y))
  change Q.map (out Y) ≫ Q.map (𝟙 Y) = 0 at h
  rwa [Q.map_id, Category.comp_id] at h

theorem via_disk {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (h : Q.map f = 0) :
    ∃ (T : CochainComplex C ℤ) (s : T ⟶ X) (_ : IsIso (Q.map s))
      (g : T ⟶ disk Y), g ≫ out Y = s ≫ f := by
  obtain ⟨T,s,hs,⟨H⟩⟩ := refine_zero f h
  have hz : δ (-1) 0 (Cochain.ofHomotopy H.symm) + Cochain.ofHom ((s ≫ f) ≫ 𝟙 Y) = 0 := by
    rw [δ_ofHomotopy, Category.comp_id]
    simp
  exact ⟨T,s,hs,mappingCocone.lift (𝟙 Y) _ _ hz, mappingCocone.lift_fst _ _ _ _⟩

end

section
variable {I : Type*} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

theorem cohomology_sums (n : ℤ) :
    PreservesColimitsOfShape (Discrete I) (HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    (HomologicalComplex.shortComplexFunctor C (.up ℤ) n ⋙ ShortComplex.homologyFunctor C))

variable [HasDerivedCategory C]

theorem map_sum_iso {X Y : I → CochainComplex C ℤ}
    (s : ∀ i, X i ⟶ Y i) (hs : ∀ i, IsIso (Q.map (s i))) :
    IsIso (Q.map (Limits.Sigma.map s)) := by
  rw [isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) n
  have : PreservesColimitsOfShape (Discrete I) H := cohomology_sums _
  have hiso : ∀ i, IsIso (H.map (s i)) := by
    intro i
    have h := (isIso_Q_map_iff_quasiIso C (s i)).mp (hs i)
    exact (quasiIsoAt_iff_isIso_homologyMap (s i) n).mp ((quasiIso_iff _).mp h n)
  have sq : sigmaComparison H X ≫ H.map (Limits.Sigma.map s) =
      Limits.Sigma.map (fun i => H.map (s i)) ≫ sigmaComparison H Y := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp]
    simp [Limits.Sigma.map]
  exact IsIso.of_isIso_fac_left sq

end
end CondensedAnalytic.LiquidTheory.Roofs
