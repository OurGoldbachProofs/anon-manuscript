import SolidDerivedAPI
import CondensedDeep.Cohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)


def reads (F : A ⥤ A) (X : A) (f : X ⟶ F.obj ProdZ) (j : ℕ) :=
  f ≫ F.map (prodπ j)

def ReadsAll (F : A ⥤ A) : Prop := ∀ X, Function.Bijective (reads F X)

lemma reads_natural {F H : A ⥤ A} (e : F ≅ H) (h : ReadsAll H) : ReadsAll F := by
  intro X
  have hn (f : X ⟶ F.obj ProdZ) (j : ℕ) :
      reads H X (f ≫ e.hom.app _) j = reads F X f j ≫ e.hom.app _ := by
    rw [reads, reads, Category.assoc, Category.assoc, e.hom.naturality]
  constructor
  · intro a b hab
    apply (cancel_mono (e.hom.app _)).mp
    apply (h X).1
    funext j
    rw [hn,hn,hab]
  · intro f
    obtain ⟨g,hg⟩ := (h X).2 (fun j => f j ≫ e.hom.app _)
    refine ⟨g ≫ e.inv.app _,funext fun j => (cancel_mono (e.hom.app _)).mp ?_⟩
    rw [← hn,Category.assoc,e.inv_hom_id_app,Category.comp_id,hg]

/-- The row description on endomorphisms determines the column description
by splitting off the zeroth coordinate of the countable power. -/
lemma columns_of_rows (F : A ⥤ A) (a : F.obj ProdZ ≅ ProdZ)
    (ha : ∀ (d : ProdZ ⟶ ProdZ) i, F.map d ≫ a.hom ≫ row i = a.hom ≫ row i ≫ d) :
    ReadsAll F := by
  intro X
  have hz : start ≫ prodπ 0 = 𝟙 _ := by rw [start_proj,ite_eq_left rfl]
  have ht : ∀ (f : X ⟶ F.obj ProdZ) i j,
      reads F X f j ≫ F.map start ≫ a.hom ≫ row i ≫ prodπ 0 =
        f ≫ a.hom ≫ row i ≫ prodπ j := by
    intro f i j
    rw [reads,Category.assoc,← Category.assoc (F.map _),← F.map_comp]
    have h := congrArg (fun g => g ≫ prodπ 0) (ha (prodπ j ≫ start) i)
    simp only [Category.assoc,hz,Category.comp_id] at h
    rw [h]
  constructor
  · intro f g he
    apply (cancel_mono a.hom).mp
    apply row_ext
    intro i
    apply Pi.hom_ext
    intro j
    change _ ≫ prodπ j = _ ≫ prodπ j
    simp only [Category.assoc, ← ht,he]
  intro f
  let c (i j : ℕ) := f j ≫ F.map start ≫ a.hom ≫ row i ≫ prodπ 0
  let b (i : ℕ) := Pi.lift (f := fun _ : ℕ => Z) (c i)
  let u := rebuild b ≫ a.inv
  have hu (i j : ℕ) : u ≫ a.hom ≫ row i ≫ prodπ j = c i j := by
    unfold u
    rw [Category.assoc,Iso.inv_hom_id_assoc,
      ← Category.assoc,rebuild_row]
    exact Pi.lift_comp_π _ _
  have hr (v : X ⟶ F.obj Z) (i : ℕ) :
      (v ≫ F.map start ≫ a.hom ≫ row i) ≫ prodπ 0 ≫ start =
        v ≫ F.map start ≫ a.hom ≫ row i := by
    rw [Category.assoc,Category.assoc,Category.assoc,← ha,← Category.assoc (F.map _),
      ← F.map_comp,← Category.assoc start,hz,Category.id_comp]
  refine ⟨u,funext fun j => ?_⟩
  have he : reads F X u j ≫ F.map start ≫ a.hom = f j ≫ F.map start ≫ a.hom := by
    apply row_ext
    intro i
    simp only [Category.assoc]
    rw [← hr (reads F X u j) i,← hr (f j) i]
    have hh := congrArg (fun g => g ≫ start) ((ht u i j).trans (hu i j))
    simpa only [c,Category.assoc] using hh
  have hh := congrArg (fun g => g ≫ a.inv ≫ F.map (prodπ 0)) he
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,← F.map_comp,hz,F.map_id,Category.comp_id] using hh

abbrev original := GoldbachNullseq.P

variable [HasDerivedCategory LightCondAb]

lemma packed_reads : ReadsAll (tensorLeft original ⋙ G 0) := by
  have := comparison_iso (CondensedAnalytic.LiquidTheory.power_solid ℕ)
  have := invert _ derived_eta 0
  have := SolidDerivedAPI.right original 0
  apply columns_of_rows _ (packed (G 0) comparison)
  intro d i
  change (G 0).map (original ◁ d) ≫ _ = _
  rw [← Category.assoc (packed _ _).hom,unpack,← Category.assoc,← Functor.map_comp,
    slice_natural,Functor.map_comp,Category.assoc]
  have he : d ≫ comparison.app ProdZ = comparison.app ProdZ ≫ (G 0).map d :=
    comparison.naturality _
  rw [Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq,Category.assoc,he,IsIso.inv_hom_id_assoc]

lemma power_reads : ReadsAll (tensorLeft ProdZ ⋙ G 0) := by
  let u := Functor.whiskerRight ((tensoringLeft A).map GoldbachNullseq.eta) (G 0)
  have : IsIso u := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => SolidDerivedAPI.left X 0)
  exact reads_natural (asIso u).symm packed_reads

end CondensedDeepExt.Solid
