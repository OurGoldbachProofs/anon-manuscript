import TensorRigidity.SwitchCycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Switch

open Matrix

variable {I J R C K : Type} [Field K]

theorem entry_of_rank [Fintype R] [Fintype C] (M : Matrix R C K)
    (h : M.rank = Fintype.card R) (r : R) : ∃ c, M r c ≠ 0 := by
  by_contra! hz
  obtain ⟨v, hv⟩ := (mulVec_surjective_iff_rank_eq_card.mpr h) (fun _ => 1)
  have he := congrFun hv r
  simp [mulVec_apply, dotProduct, Matrix.row_apply, hz] at he

theorem rank_of_axes [Fintype R] [Fintype C] [DecidableEq R] (M : Matrix R C K)
    (h : ∀ r, ∃ c a, a ≠ 0 ∧ M.col c = Pi.single r a) : M.rank = Fintype.card R := by
  apply LinearIndependent.rank_matrix
  apply vecMul_injective_iff.mp
  intro v w hv
  funext r
  obtain ⟨c, a, ha, he⟩ := h r
  have eq : (v ᵥ* M) c = (w ᵥ* M) c := congrFun hv c
  rw [vecMul_apply, vecMul_apply, he, dotProduct_single, dotProduct_single] at eq
  exact mul_right_cancel₀ ha eq

inductive Label (I J S : Type) where
  | hub (i : I)
  | guard (i : I)
  | copy (i : I)
  | ban (i : I) (a : S)
  | clause (j : J)
  deriving DecidableEq, Fintype

inductive Tail (I J S : Type) where
  | pureGuard (i : I)
  | mixedGuard (i : I)
  | pureHub (i : I)
  | mixedBan (i : I) (a : S)
  | mixedClause (i : I)
  | pureClause (j : J)
  deriving DecidableEq, Fintype

abbrev Slope (K : Type) [Field K] := {a : K // a ≠ 0 ∧ a ≠ 1}

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (s : Equiv.Perm I) (cl : I → J) (pos : I → Bool) (x y : I → K)

/-- One representative of each required tail column of the first flattening.
The other columns are contained in the hub coordinates. -/
def columns : Tail I J (Slope K) → Label I J (Slope K) → K
  | .pureGuard i => Pi.single (.hub i) (y i)
  | .mixedGuard i => Pi.single (.guard i) (y i)
  | .pureHub i =>
      Pi.single (.copy (if pos i then i else s i)) (y i - x i) +
      Pi.single (.copy (if pos i then s i else i)) (x i)
  | .mixedBan i a => Pi.single (.ban i a) (x i - a.val * y i)
  | .mixedClause i => Pi.single (.clause (cl i)) (x i)
  | .pureClause j => fun r => match r with
      | .hub i => if cl i = j then x i else 0
      | _ => 0

def witnessMatrix : Matrix (Label I J (Slope K)) (Tail I J (Slope K)) K :=
  Matrix.of fun r t => columns s cl pos x y t r

theorem pure_column (i : I) (h : Allowed (x i) (y i)) :
    columns s cl pos x y (.pureHub i) =
      Pi.single (.copy (selectRow s (decode pos x) i)) (y i) := by
  obtain ⟨hy, hx⟩ := (allowed_iff _ _).mp h
  rcases hx with h | h <;> cases hp : pos i <;>
    simp [columns, h, hp, hy, decode, selectRow]

variable [Fintype I] [Fintype J] [Fintype K]

def Full : Prop := (witnessMatrix s cl pos x y).rank = Fintype.card (Label I J (Slope K))

theorem full_allowed (h : Full s cl pos x y) (i : I) : Allowed (x i) (y i) := by
  constructor
  · obtain ⟨c, hc⟩ := entry_of_rank _ h (.guard i)
    change columns s cl pos x y c (.guard i) ≠ 0 at hc
    cases c <;> simp [columns, Pi.single_apply] at hc
    obtain ⟨rfl, hy⟩ := hc
    exact hy
  · intro a ha hb
    let u : Slope K := ⟨a, ha, hb⟩
    obtain ⟨c, hc⟩ := entry_of_rank _ h (.ban i u)
    change columns s cl pos x y c (.ban i u) ≠ 0 at hc
    cases c <;> simp [columns, Pi.single_apply] at hc
    obtain ⟨rfl, rfl, h'⟩ := hc
    exact h'

theorem full_clause (h : Full s cl pos x y) (j : J) : ∃ i, cl i = j ∧ x i ≠ 0 := by
  obtain ⟨c, hc⟩ := entry_of_rank _ h (.clause j)
  change columns s cl pos x y c (.clause j) ≠ 0 at hc
  cases c <;> simp [columns, Pi.single_apply] at hc
  exact ⟨_, hc.1.symm, hc.2⟩

theorem full_select (h : Full s cl pos x y) : Function.Surjective (selectRow s (decode pos x)) := by
  intro i
  obtain ⟨c, hc⟩ := entry_of_rank _ h (.copy i)
  change columns s cl pos x y c (.copy i) ≠ 0 at hc
  cases c with
  | pureHub k =>
    rw [pure_column s cl pos x y k (full_allowed s cl pos x y h k)] at hc
    simp [Pi.single_apply] at hc
    exact ⟨k, hc.1.symm⟩
  | _ => simp [columns] at hc

theorem full_iff :
    Full s cl pos x y ↔ (∀ i, Allowed (x i) (y i)) ∧
      (∀ i, decode pos x (s i) = decode pos x i) ∧
      ∀ j, ∃ i, cl i = j ∧ x i ≠ 0 := by
  constructor
  · intro h
    exact ⟨full_allowed s cl pos x y h, (select_injective _ _).mp
      (Finite.injective_iff_surjective.mpr (full_select s cl pos x y h)), full_clause s cl pos x y h⟩
  · rintro ⟨ha, hs, hc⟩
    apply rank_of_axes
    intro r
    cases r with
    | hub i => exact ⟨.pureGuard i, _, (ha i).1, rfl⟩
    | guard i => exact ⟨.mixedGuard i, _, (ha i).1, rfl⟩
    | ban i a => exact ⟨.mixedBan i a, _, (ha i).2 a a.property.1 a.property.2, rfl⟩
    | clause j =>
      obtain ⟨i, rfl, hi⟩ := hc j
      exact ⟨.mixedClause i, _, hi, rfl⟩
    | copy i =>
      obtain ⟨k, rfl⟩ := Finite.injective_iff_surjective.mp ((select_injective _ _).mpr hs) i
      exact ⟨.pureHub k, _, (ha k).1, pure_column s cl pos x y k (ha k)⟩

/-- On the representative columns, attaining full row rank is equivalent to
satisfying the formula. No hypothesis on clause length or the field size is needed. -/
theorem assignment_iff (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {V : Type} (owner : I → V) (ho : Cycles s owner) :
    (∃ x y : I → K, Full s cl pos x y) ↔ ∃ b, Satisfies owner cl pos b := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨_, hi, ht⟩ := (full_iff s cl pos x y).mp h
    obtain ⟨b, hb⟩ := cycles_constant s owner _ ho hi
    refine ⟨b, fun j => ?_⟩
    obtain ⟨i, hi', hx⟩ := ht j
    exact ⟨i, hi', (hb i).trans ((decode_eq pos x i).mpr hx)⟩
  · rintro ⟨b, hb⟩
    let x : I → K := fun i => if b (owner i) = pos i then 1 else 0
    refine ⟨x, fun _ => 1, (full_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      rw [allowed_iff]
      unfold x
      split <;> simp
    · have he (i : I) : decode pos x i = b (owner i) := by
        cases h : b (owner i) <;> cases k : pos i <;> simp [decode, x, h, k]
      intro i
      rw [he, he, ← (ho i (s i)).mpr ⟨1, rfl⟩]
    · intro j
      obtain ⟨i, hi, he⟩ := hb j
      exact ⟨i, hi, by simp [x, he]⟩

end TensorRigidity.Switch
