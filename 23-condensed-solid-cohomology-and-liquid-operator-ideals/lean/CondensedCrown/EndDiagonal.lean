import CondensedCrown.EndCompact

/-! Diagonals and the central action of constant sequences. -/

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


def matrixOf (hp : 2 ≤ p) (f : Operator p) (h : columns f) : matrices p :=
  ⟨End.of f,(columns_iff hp f).mpr h⟩

def diagonalOp (x : ℕ → Scalar p) : Operator p :=
  assemble fun i => coord (Adic p) i ≫ (x i).asHom

lemma diag_output (x : ℕ → Scalar p) (i : ℕ) :
    diagonalOp x ≫ coord _ i = coord (Adic p) i ≫ (x i).asHom := assemble_coord _ i

lemma diag_input (x : ℕ → Scalar p) (j : ℕ) :
    single _ j ≫ diagonalOp x = (x j).asHom ≫ single _ j := by
  apply Pi.hom_ext
  intro i
  change (_ ≫ _) ≫ coord _ i = (_ ≫ _) ≫ coord _ i
  rw [Category.assoc,Category.assoc,diag_output,← Category.assoc,single_coord]
  split
  · subst i
    rw [Category.id_comp,Category.comp_id]
  rw [zero_comp,comp_zero]

lemma diag_cell (x : ℕ → Scalar p) (i j : ℕ) :
    cell (diagonalOp x) i j = if i = j then x i else 0 := by
  apply End.ext
  change single _ _ ≫ diagonalOp x ≫ coord _ _ = _
  rw [diag_output,← Category.assoc,single_coord]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,Category.id_comp]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,zero_comp]
  rfl

def diag (hp : 2 ≤ p) (x : ℕ → Scalar p) : matrices p :=
  matrixOf hp (diagonalOp x) (by
    intro j n
    refine ⟨j+1,fun i hi => ?_⟩
    rw [diag_cell,ite_eq_right (by omega : i ≠ j),map_zero])

lemma left_diag (hp : 2 ≤ p) (x : ℕ → Scalar p) (f : matrices p) (i j : ℕ) :
    cell (raw (diag hp x * f)) i j = x i * cell (raw f) i j := by
  apply End.ext
  change single _ j ≫ (raw f ≫ diagonalOp x) ≫ coord _ i = (single _ j ≫ raw f ≫ coord _ i) ≫ _
  rw [Category.assoc (raw f),diag_output,Category.assoc,Category.assoc (raw f)]

lemma right_diag (hp : 2 ≤ p) (x : ℕ → Scalar p) (f : matrices p) (i j : ℕ) :
    cell (raw (f * diag hp x)) i j = cell (raw f) i j * x j := by
  apply End.ext
  change single _ j ≫ (diagonalOp x ≫ raw f) ≫ coord _ i = _ ≫ single _ j ≫ raw f ≫ coord _ i
  rw [Category.assoc (diagonalOp x),← Category.assoc,diag_input,Category.assoc]

def constant (hp : 2 ≤ p) : Scalar p →+* matrices p where
  toFun x := diag hp (fun _ => x)
  map_one' := by
    apply Subtype.ext
    apply End.ext
    apply Pi.hom_ext
    intro i
    change diagonalOp (fun _ => (1 : Scalar p)) ≫ coord _ i = 𝟙 _ ≫ coord _ i
    rw [diag_output,Category.id_comp]
    exact Category.comp_id _
  map_mul' x y := by
    apply Subtype.ext
    apply End.ext
    apply Pi.hom_ext
    intro i
    change diagonalOp (fun _ => x*y) ≫ coord _ i =
      (diagonalOp (fun _ => y) ≫ diagonalOp (fun _ => x)) ≫ coord _ i
    rw [diag_output,Category.assoc,diag_output,← Category.assoc,diag_output,Category.assoc]
    rfl
  map_zero' := by
    apply Subtype.ext
    apply End.ext
    apply Pi.hom_ext
    intro i
    change diagonalOp (fun _ => (0 : Scalar p)) ≫ coord _ i = (0 : Operator p) ≫ coord _ i
    rw [diag_output,zero_comp]
    exact comp_zero
  map_add' x y := by
    apply Subtype.ext
    apply End.ext
    apply Pi.hom_ext
    intro i
    change diagonalOp (fun _ => x+y) ≫ coord _ i =
      (diagonalOp (fun _ => x) + diagonalOp (fun _ => y)) ≫ coord _ i
    rw [Preadditive.add_comp,diag_output,diag_output,diag_output]
    exact Preadditive.comp_add _ _ _ _ _ _

def scalarAction (hp : 2 ≤ p) : Scalar p →+* End (corona p) :=
  (operate p).comp (constant hp)

theorem scalar_central (hp : 2 ≤ p) (x : Scalar p) :
    scalarAction hp x ∈ Subring.center (End (corona p)) := by
  rw [Subring.mem_center_iff]
  intro g
  obtain ⟨f,rfl⟩ := operate_surjective hp g
  change operate p f * operate p (diag hp (fun _ => x)) =
    operate p (diag hp (fun _ => x)) * operate p f
  rw [← map_mul,← map_mul]
  apply congrArg (operate p)
  apply Subtype.ext
  apply End.ext
  apply matrix_ext hp
  intro i j
  exact (right_diag hp (fun _ => x) f i j).trans ((commute_scalar hp _ _).trans (left_diag hp (fun _ => x) f i j).symm)

theorem scalar_faithful (hp : 2 ≤ p) : Function.Injective (scalarAction hp) := by
  intro a b hab
  apply sub_eq_zero.mp
  let x := a - b
  have h : scalarAction hp x = 0 := (map_sub (scalarAction hp) a b).trans (sub_eq_zero.mpr hab)
  have k := (ideal_criterion hp (diag hp (fun _ => x))).mp h
  apply digit_ext hp
  intro n
  obtain ⟨N,hN⟩ := k n
  have e := hN N le_rfl N
  change digit p n (cell (diagonalOp (fun _ => x)) N N) = 0 at e
  rw [diag_cell,ite_eq_left rfl] at e
  rw [map_zero]
  exact e

end CondensedCrown.Corona
