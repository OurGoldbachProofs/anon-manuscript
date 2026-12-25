import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

namespace GraphMatroidExt
open Matrix Finset
abbrev B := ZMod 2

variable {J V : Type*}
abbrev Slot (J : Type*) := J × Fin 3

structure Formula (J V : Type*) where
  name : Slot J → V
  value : Slot J → Bool

def Sat (F : Formula J V) : Prop :=
  ∃ a : V → Bool, ∀ j, ∃ i, a (F.name (j,i)) = F.value (j,i)

def BadPair (F : Formula J V) (u v : Slot J) :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (F.name u = F.name v ∧ F.value u ≠ F.value v)

abbrev Pairs (F : Formula J V) := {e : Slot J × Slot J // BadPair F e.1 e.2}

def oddRows (y : Slot J → B) := ∀ j, ∑ i : Fin 3, y (j,i) = 1

def Compatible (F : Formula J V) (y : Slot J → B) :=
  ∀ u v, BadPair F u v → y u = 0 ∨ y v = 0

theorem slotSelection (F : Formula J V) :
    Sat F ↔ ∃ y, oddRows y ∧ Compatible F y := by
  classical
  constructor
  · rintro ⟨a,h⟩
    choose i hi using h
    refine ⟨fun u => if u.2 = i u.1 then 1 else 0, fun j => by simp, ?_⟩
    rintro ⟨j,r⟩ ⟨k,s⟩ e
    by_cases h1 : r = i j
    · by_cases h2 : s = i k
      · subst r s
        exfalso
        rcases e with ⟨eq,ne⟩|⟨eq,ne⟩
        · exact ne (congrArg i eq)
        · exact ne ((hi j).symm.trans ((congrArg a eq).trans (hi k)))
      · right
        simp [h2]
    · left
      simp [h1]
  · rintro ⟨y,h,ok⟩
    refine ⟨fun v => decide (∃ u, F.name u = v ∧ y u ≠ 0 ∧ F.value u = true), ?_⟩
    intro j
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i : Fin 3, y (j,i) ≠ 0 by
      rw [h j]; exact one_ne_zero)
    refine ⟨i, ?_⟩
    cases hv : F.value (j,i)
    · apply decide_eq_false
      rintro ⟨u,hu,hy,ht⟩
      exact hi ((ok u (j,i) (Or.inr ⟨hu, by rw [hv,ht]; decide⟩)).resolve_left hy)
    · exact decide_eq_true ⟨(j,i), rfl, hi, hv⟩

def edgeBlock (x y : B) : Matrix (Fin 2) (Fin 2) B := !![x, 1; 1, y]

theorem edgeCriterion (x y : B) : (edgeBlock x y).det ≠ 0 ↔ x = 0 ∨ y = 0 := by
  rw [det_fin_two]
  suffices h : ∀ a b : B, a * b - 1 * 1 ≠ 0 ↔ a = 0 ∨ b = 0 from h x y
  decide

def copies (F : Formula J V) (y : Slot J → B) (x : Fin 2 × Pairs F → B) :=
  ∀ e, x (0,e) = y e.val.1 ∧ x (1,e) = y e.val.2

noncomputable def conflictMatrix (F : Formula J V) [DecidableEq (Pairs F)]
    (x : Fin 2 × Pairs F → B) :=
  blockDiagonal (fun e : Pairs F => edgeBlock (x (0,e)) (x (1,e)))

theorem diagonalForm (F : Formula J V) [DecidableEq (Pairs F)]
    (x : Fin 2 × Pairs F → B) :
    conflictMatrix F x = conflictMatrix F 0 + diagonal x := by
  ext ⟨i,e⟩ ⟨j,d⟩
  by_cases he : e = d
  · subst d
    fin_cases i <;> fin_cases j <;> simp [conflictMatrix, edgeBlock, diagonal]
  · simp [conflictMatrix, blockDiagonal_apply, he, diagonal]

theorem satToDiagonal (F : Formula J V) [DecidableEq (Pairs F)] [Fintype (Pairs F)] :
    Sat F ↔ ∃ x, (∃ y, oddRows y ∧ copies F y x) ∧ (conflictMatrix F x).det ≠ 0 := by
  rw [slotSelection]
  simp only [conflictMatrix, det_blockDiagonal, Finset.prod_ne_zero_iff, mem_univ, forall_true_left,
    edgeCriterion]
  constructor
  · rintro ⟨y,ho,hc⟩
    refine ⟨fun t => if t.1 = 0 then y t.2.val.1 else y t.2.val.2, ⟨y, ho, ?_⟩, ?_⟩
    · intro e
      simp
    · intro e
      simpa using hc e.val.1 e.val.2 e.property
  · rintro ⟨x,⟨y,ho,hc⟩,h⟩
    refine ⟨y,ho,fun u v hv => ?_⟩
    let e : Pairs F := ⟨(u,v),hv⟩
    have hh := h e
    rw [(hc e).1,(hc e).2] at hh
    exact hh

end GraphMatroidExt
