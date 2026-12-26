import CondensedCrown.EndCompact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-! One compact light profinite test surjects onto the quotient.
Consequently maps into filtered unions of subobjects have bounded image. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


abbrev Tape (p : ℕ) := ℕ → (∀ n, Digit p n)

def compatibleTapes (p : ℕ) : Set (Tape p) :=
  {x | ∀ i n, transition (fixedBase p) n (x i (n+1)) = x i n}

lemma tape_continuous (p i n : ℕ) : Continuous (fun x : Tape p => x i n) :=
  (continuous_apply (A := Digit p) n).comp (continuous_apply (A := fun _ : ℕ => ∀ m, Digit p m) i)

lemma closed_tapes (p : ℕ) : IsClosed (compatibleTapes p) := by
  simp only [compatibleTapes,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro n
  apply isClosed_eq
  · exact (continuous_of_discreteTopology (f := transition (fixedBase p) n)).comp
      (tape_continuous p i (n+1))
  exact tape_continuous p i n

lemma digit_ne (p n : ℕ) [Fact p.Prime] : NeZero (place (fixedBase p) n) :=
  ⟨(place_pos (w := fixedBase p) (fun _ => (Fact.out : p.Prime).two_le) n).ne'⟩

attribute [local instance] digit_ne
variable [Fact p.Prime]

lemma tapes_compact (p : ℕ) [Fact p.Prime] : CompactSpace (compatibleTapes p) :=
  isCompact_iff_compactSpace.mp (closed_tapes p).isCompact

attribute [local instance] tapes_compact

def parameter (p : ℕ) [Fact p.Prime] : LightProfinite.{0} := by
  exact LightProfinite.of (compatibleTapes p)

def tape (p i : ℕ) [Fact p.Prime] : Family (fixedBase p) (parameter p) :=
  fun n => ⟨fun t => (show compatibleTapes p from t).val i n,
    (IsLocallyConstant.iff_continuous _).mpr
      ((tape_continuous p i n).comp continuous_subtype_val)⟩

lemma allTapes (p i : ℕ) [Fact p.Prime] :
    ∃ x : LiquidNullSequence.Free (parameter p) ⟶ Adic p, residues x = tape p i :=
  residues_surjective (w := fixedBase p) (fun _ => (Fact.out : p.Prime).two_le)
    (fun n t => (show compatibleTapes p from t).property i n)

def evaluateAll (p : ℕ) [Fact p.Prime] : LiquidNullSequence.Free (parameter p) ⟶ series p :=
  assemble (fun i => (allTapes p i).choose)

def record {T : LightProfinite.{0}} (u : LiquidNullSequence.Free T ⟶ series p) :
    T ⟶ parameter p := by
  let f (t : T) : Tape p := fun i n => residues (u ≫ coord _ i) n t
  have hc : Continuous f := continuous_pi fun i => continuous_pi fun n =>
    (residues (u ≫ coord _ i) n).continuous
  have h (t : T) : f t ∈ compatibleTapes p := fun i n => residues_compatible _ n t
  exact CompHausLike.ofHom _ ⟨fun t => (⟨f t,h t⟩ : compatibleTapes p),hc.subtype_mk h⟩

lemma evaluate_record {T : LightProfinite.{0}} (u : LiquidNullSequence.Free T ⟶ series p) :
    freeProfinite.map (record u) ≫ evaluateAll p = u := by
  apply Pi.hom_ext
  intro i
  change (_ ≫ evaluateAll p) ≫ coord _ i = _ ≫ coord _ i
  rw [Category.assoc,evaluateAll,assemble_coord]
  apply Crt.section_ext (w := fixedBase p) (fun _ => (Fact.out : p.Prime).two_le)
  intro n t
  rw [residues_natural,(allTapes p i).choose_spec]
  rfl

lemma cover_epi (p : ℕ) [Fact p.Prime] : Epi (evaluateAll p) := by
  constructor
  intro X f g h
  apply hom_ext_freeSections
  intro T u
  rw [← evaluate_record u,Category.assoc,Category.assoc,h]

theorem bounded_stage {F : ℕ ⥤ LightCondAb} {c : Cocone F} (hc : IsColimit c)
    (hm : ∀ i, Mono (c.ι.app i)) (f : corona p ⟶ c.pt) :
    ∃ i, ∃ u : corona p ⟶ F.obj i, u ≫ c.ι.app i = f := by
  let T := parameter p
  have := cover_epi p
  let a := evaluateAll p ≫ ontoQ p
  have : Epi a := by unfold a; infer_instance
  have := isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp (free_finitelyPresentable T)
  have h := isColimitOfPreserves (coyoneda.obj (.op (LiquidNullSequence.Free T))) hc
  obtain ⟨i,u,hu⟩ := Types.jointly_surjective_of_isColimit h (a ≫ f)
  change LiquidNullSequence.Free T ⟶ F.obj i at u
  change u ≫ c.ι.app i = a ≫ f at hu
  have := hm i
  have hz : kernel.ι a ≫ u = 0 := by
    apply (cancel_mono (c.ι.app i)).mp
    rw [Category.assoc,hu,← Category.assoc,kernel.condition,zero_comp,zero_comp]
  refine ⟨i,Abelian.epiDesc a u hz,(cancel_epi a).mp ?_⟩
  rw [← Category.assoc,Abelian.comp_epiDesc,hu]

end CondensedCrown.Corona
