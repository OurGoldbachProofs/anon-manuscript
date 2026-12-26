import CondensedFrontier.Dilation
import CondensedFrontier.Union

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier.Scale
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {T : LightProfinite.{0}}

lemma represent (hp : 2 ≤ p) (u : Fr T ⟶ integral p) :
    ∃ a : Weight, ∃ v : Fr T ⟶ series p, v ≫ leg hp a = u := by
  let s : Fr T ⟶ nullObject (Adic p) := u
  let v (i : ℕ) := s ≫ item _ i
  let P := fun i n => ∀ t, residues (w := fixedBase p) (v i) n t = 0
  have h : ∀ i, P i 0 := by
    intro i t
    exact (ZMod.subsingleton_iff.mpr (show place (fixedBase p) 0 = 1 from rfl)).elim _ _
  obtain ⟨a,ha⟩ := diagonal_choice P h (uniform_tail s)
  choose z hz using fun i => divide_section hp (v i) (a.val i) (ha i)
  refine ⟨a,assemble z,?_⟩
  have : Mono (embed p) := integral_mono hp
  apply (cancel_mono (embed p)).mp
  rw [Category.assoc,leg_spec]
  apply Pi.hom_ext
  intro i
  change _ ≫ coord _ i = (s ≫ includeSeq _) ≫ coord _ i
  rw [Category.assoc,dilate_coord,Preadditive.comp_nsmul,assemble_coord,hz,
    Category.assoc,includeSeq,assemble_coord]

def union (hp : 2 ≤ p) : IsColimit (cone hp) :=
  bySections _ (leg_mono hp) (fun _ => represent hp)

def boxes : Weight × Weight ⥤ Weight where
  obj u := box u.1 u.2
  map f := homOfLE (box_mono (leOfHom f.1) (leOfHom f.2))

def gridCone (hp : 2 ≤ p) : Cocone (boxes ⋙ stages hp) := (cone hp).whisker boxes

def gridUnion (hp : 2 ≤ p) : IsColimit (gridCone hp) := by
  apply bySections _ (fun j => leg_mono hp (boxes.obj j))
  intro T x
  obtain ⟨w,v,rfl⟩ := represent hp x
  obtain ⟨a,ha⟩ := square_cofinal w
  refine ⟨(a,a),v ≫ (stages hp).map (homOfLE ha),?_⟩
  change (_ ≫ _) ≫ (cone hp).ι.app (box a a) = _
  exact (Category.assoc _ _ _).trans (congrArg (v ≫ ·) ((cone hp).w (homOfLE ha)))

end CondensedFrontier.Scale
