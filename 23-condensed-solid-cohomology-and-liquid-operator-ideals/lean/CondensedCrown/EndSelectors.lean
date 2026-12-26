import CondensedCrown.EndDiagonal

/-! Coordinate inclusions and projections, with the shift as a special case. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


section Selectors
variable (u : ℕ → ℕ) (hu : StrictMono u)

def pickOp (p : ℕ) : Operator p :=
  assemble fun i => coord (Adic p) (u i)

lemma pick_coord (p i : ℕ) :
    pickOp u p ≫ coord _ i = coord (Adic p) (u i) := assemble_coord _ i

def pick (hp : 2 ≤ p) (hu : StrictMono u) : matrices p :=
  matrixOf hp (pickOp u p) (by
    intro j n
    refine ⟨j+1,fun i hi => ?_⟩
    have e : cell (pickOp u p) i j = 0 := by
      apply End.ext
      change single _ j ≫ pickOp u p ≫ coord _ i = 0
      rw [pick_coord,single_coord,ite_eq_right ((lt_of_lt_of_le (show j < i from hi) (hu.id_le i)).ne)]
    rw [e,map_zero])

def placeOp (p : ℕ) : Operator p := by
  classical
  exact assemble (fun i => if h : i ∈ Set.range u then coord (Adic p) h.choose else 0)

lemma place_coord (hu : StrictMono u) (p j : ℕ) :
    placeOp u p ≫ coord _ (u j) = coord (Adic p) j := by
  classical
  have h : u j ∈ Set.range u := ⟨j,rfl⟩
  rw [placeOp,assemble_coord,dite_eq_left h,hu.injective h.choose_spec]

lemma place_other (p i : ℕ) (hi : i ∉ Set.range u) :
    placeOp u p ≫ coord _ i = 0 := by
  classical
  rw [placeOp,assemble_coord,dite_eq_right hi]

lemma place_input (hu : StrictMono u) (p j : ℕ) :
    single _ j ≫ placeOp u p = single (Adic p) (u j) := by
  apply Pi.hom_ext
  intro i
  change (_ ≫ _) ≫ coord _ i = _ ≫ coord _ i
  rw [Category.assoc,single_coord]
  by_cases hi : i ∈ Set.range u
  · obtain ⟨a,rfl⟩ := hi
    rw [place_coord u hu,single_coord]
    simp only [hu.injective.eq_iff]
  rw [place_other u p i hi,comp_zero,ite_eq_right (fun h => hi ⟨j,h⟩)]

def put (hp : 2 ≤ p) (hu : StrictMono u) : matrices p :=
  matrixOf hp (placeOp u p) (by
    intro j n
    refine ⟨u j + 1,fun i hi => ?_⟩
    have e : cell (placeOp u p) i j = 0 := by
      apply End.ext
      change single _ j ≫ placeOp u p ≫ coord _ i = 0
      rw [← Category.assoc,place_input u hu,single_coord,
        ite_eq_right (by omega : u j ≠ i)]
    rw [e,map_zero])

lemma pick_cell (hp : 2 ≤ p) (hu : StrictMono u) (f : matrices p) (i j : ℕ) :
    cell (raw (pick u hp hu * f)) i j = cell (raw f) (u i) j := by
  apply End.ext
  change single _ j ≫ (raw f ≫ pickOp u p) ≫ coord _ i = _
  rw [Category.assoc,pick_coord]
  rfl

lemma put_cell (hp : 2 ≤ p) (hu : StrictMono u) (f : matrices p) (i j : ℕ) :
    cell (raw (f * put u hp hu)) i j = cell (raw f) i (u j) := by
  apply End.ext
  change single _ j ≫ (placeOp u p ≫ raw f) ≫ coord _ i = _
  rw [Category.assoc,← Category.assoc,place_input u hu]
  rfl

lemma pick_put (hp : 2 ≤ p) (hu : StrictMono u) :
    pick u hp hu * put u hp hu = 1 := by
  apply Subtype.ext
  apply End.ext
  apply Pi.hom_ext
  intro i
  change (placeOp u p ≫ pickOp u p) ≫ coord _ i = 𝟙 _ ≫ coord _ i
  rw [Category.assoc,pick_coord,place_coord u hu,Category.id_comp]

end Selectors

lemma next_strict : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h

def rightShift (hp : 2 ≤ p) := put Nat.succ hp next_strict
def leftShift (hp : 2 ≤ p) := pick Nat.succ hp next_strict

lemma right_shift_eq (hp : 2 ≤ p) : raw (rightShift hp) = shiftRight (Adic p) := by
  apply Pi.hom_ext
  intro i
  change placeOp Nat.succ p ≫ coord _ i = shiftRight _ ≫ coord _ i
  cases i with
  | zero =>
    rw [shift_zero,place_other]
    rintro ⟨j,hj⟩; omega
  | succ i => rw [shift_succ,place_coord Nat.succ next_strict]

lemma left_shift_eq (hp : 2 ≤ p) : raw (leftShift hp) = shiftLeft (Adic p) := rfl

lemma shift_defect (hp : 2 ≤ p) :
    raw (1 - rightShift hp * leftShift hp) = coord (Adic p) 0 ≫ single (Adic p) 0 := by
  change 𝟙 _ - (raw (leftShift hp) ≫ raw (rightShift hp)) = _
  rw [left_shift_eq,right_shift_eq,sub_eq_iff_eq_add]
  exact (split_product _).symm

def shift_unit (hp : 2 ≤ p) : (End (corona p))ˣ where
  val := operate p (rightShift hp)
  inv := operate p (leftShift hp)
  val_inv := by
    have h : operate p (1 - rightShift hp * leftShift hp) = 0 := by
      rw [ideal_criterion hp,← compact_iff hp,shift_defect,Category.assoc,single_killed hp,comp_zero]
    rw [RingHom.map_sub (operate p) 1 (rightShift hp * leftShift hp),map_one,map_mul] at h
    exact (sub_eq_zero.mp h).symm
  inv_val := by
    rw [← map_mul,leftShift,rightShift,pick_put,map_one]

end CondensedCrown.Corona
