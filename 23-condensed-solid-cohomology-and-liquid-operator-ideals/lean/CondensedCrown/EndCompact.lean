import CondensedCrown.EndEntries
import CondensedFrontier.Uniform

/-! The quotient ideal is finite support at each finite level.
The input family of all basis vectors is itself a compact test. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


lemma zero_on_family (hp : 2 ≤ p) {T : LightProfinite.{0}}
    (u : LiquidNullSequence.Free T ⟶ series p) :
    u ≫ ontoQ p = 0 ↔ uniformNull (fun i => u ≫ coord _ i) := by
  have := integral_mono hp
  rw [uniform_iff hp]
  constructor
  · intro h
    let v := Abelian.monoLift (includeSeq (Adic p)) u h
    have hv : v ≫ includeSeq _ = u := Abelian.monoLift_comp _ _ _
    refine ⟨v,fun i => ?_,fun y hy => ?_⟩
    · rw [← hv,Category.assoc,includeSeq,assemble_coord]
    apply (cancel_mono (includeSeq (Adic p))).mp
    rw [hv]
    apply Pi.hom_ext
    intro i
    change (_ ≫ _) ≫ coord _ i = _ ≫ coord _ i
    rw [Category.assoc,includeSeq,assemble_coord,hy]
  rintro ⟨v,hv,_⟩
  have hu : v ≫ includeSeq _ = u := by
    apply Pi.hom_ext
    intro i
    change (_ ≫ _) ≫ coord _ i = _ ≫ coord _ i
    rw [Category.assoc,includeSeq,assemble_coord,hv]
  rw [← hu,Category.assoc,show includeSeq (Adic p) ≫ ontoQ p = 0 from
    cokernel.condition _,comp_zero]

theorem compact_iff (hp : 2 ≤ p) (f : Operator p) :
    f ≫ ontoQ p = 0 ↔ decays f := by
  constructor
  · intro h n
    let u := etaLift ≫ fromIntegers p ≫ f
    have hu : u ≫ ontoQ p = 0 := by rw [Category.assoc,Category.assoc,h,comp_zero,comp_zero]
    obtain ⟨N,hN⟩ := ((zero_on_family hp u).mp hu) n
    refine ⟨N,fun i hi j => ?_⟩
    have e := hN i hi (OnePoint.some j)
    rw [digit_spec]
    let t := point (OnePoint.some j)
    have hz : pointOne p ≫ (cell f i j).asHom = freeProfinite.map t ≫ u ≫ coord _ i := by
      change pointOne p ≫ single _ j ≫ f ≫ coord _ i = _ ≫ (etaLift ≫ _ ≫ f) ≫ _
      rw [← Category.assoc,← from_basis,dirac]
      simp only [Category.assoc]
      rfl
    rw [hz,residues_natural]
    exact e
  intro h
  apply hom_ext_freeSections
  intro T u
  rw [comp_zero,← Category.assoc,zero_on_family hp]
  intro n
  obtain ⟨N,hN⟩ := h n
  refine ⟨N,fun i hi t => ?_⟩
  simp only [residues,Category.assoc,row_zero hp i n (hN i hi),comp_zero,
    map_zero (readLC _ (A := ZMod _))]
  rfl

def columns (f : Operator p) : Prop :=
  ∀ j n, ∃ N, ∀ i ≥ N, digit p n (cell f i j) = 0

lemma columns_iff (hp : 2 ≤ p) (f : Operator p) :
    embedding p ≫ f ≫ ontoQ p = 0 ↔ columns f := by
  have e (j : ℕ) :
      (basis j ≫ generators p) ≫ embedding p ≫ f ≫ ontoQ p =
        (pointOne p ≫ single (Adic p) j ≫ f) ≫ ontoQ p := by
    rw [← Category.assoc (basis j ≫ generators p),generator_grid]
    simp only [Category.assoc]
  constructor
  · intro h j n
    have hj := (e j).symm
    rw [h,comp_zero] at hj
    obtain ⟨N,hN⟩ := ((zero_on_family hp _).mp hj) n
    refine ⟨N,fun i hi => ?_⟩
    rw [digit_spec]
    have eq := hN i hi PUnit.unit
    simp only [Category.assoc] at eq
    exact eq
  intro h
  apply (dense hp (quotient_complete hp)).1
  funext j
  change (basis j ≫ generators p) ≫ _ = (basis j ≫ generators p) ≫ 0
  rw [comp_zero,e,zero_on_family hp]
  intro n
  obtain ⟨N,hN⟩ := h j n
  refine ⟨N,fun i hi t => ?_⟩
  simp only [Category.assoc,Subsingleton.elim t PUnit.unit]
  exact (digit_spec n (cell f i j)).symm.trans (hN i hi)

lemma col_finite (hp : 2 ≤ p) (f : matrices p) : columns (raw f) :=
  (columns_iff hp _).mp f.property

theorem ideal_criterion (hp : 2 ≤ p) (f : matrices p) :
    operate p f = 0 ↔ decays (raw f) := by
  rw [← compact_iff hp]
  change End.of (act p _) = 0 ↔ _
  have h : ontoQ p ≫ act p (entry f) = raw f ≫ ontoQ p := action _
  rw [← h,← show ontoQ p ≫ (0 : corona p ⟶ corona p) = 0 from comp_zero,
    cancel_epi]
  exact ⟨fun e => congrArg End.asHom e,fun e => End.ext e⟩

end CondensedCrown.Corona
