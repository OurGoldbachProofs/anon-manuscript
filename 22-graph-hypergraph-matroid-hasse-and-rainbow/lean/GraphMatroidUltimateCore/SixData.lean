import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-!
Two covers of the 20 three-element subsets. The eight permutations are specified
by their values, in increasing order of the argument, with inverse tables checked.
-/

namespace GraphMatroidUltimate

open Equiv Finset

def sixTriple : Finset (Fin 6) := {0, 1, 2}

def sixTriples : Finset (Finset (Fin 6)) := univ.powersetCard 3

def sixPath0 : Perm (Fin 6) where
  toFun := ![3, 4, 5, 0, 1, 2]
  invFun := ![3, 4, 5, 0, 1, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath1 : Perm (Fin 6) where
  toFun := ![3, 5, 0, 1, 2, 4]
  invFun := ![2, 3, 4, 0, 5, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath2 : Perm (Fin 6) where
  toFun := ![4, 0, 5, 1, 2, 3]
  invFun := ![1, 3, 4, 5, 0, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath3 : Perm (Fin 6) where
  toFun := ![4, 5, 0, 1, 3, 2]
  invFun := ![2, 3, 5, 4, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath4 : Perm (Fin 6) where
  toFun := ![4, 5, 0, 2, 1, 3]
  invFun := ![2, 4, 3, 5, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath5 : Perm (Fin 6) where
  toFun := ![4, 5, 1, 0, 2, 3]
  invFun := ![3, 2, 4, 5, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath6 : Perm (Fin 6) where
  toFun := ![5, 0, 1, 2, 3, 4]
  invFun := ![1, 2, 3, 4, 5, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPath7 : Perm (Fin 6) where
  toFun := ![5, 4, 0, 1, 2, 3]
  invFun := ![2, 3, 4, 5, 1, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sixPatterns : Finset (Perm (Fin 6)) :=
  {sixPath0, sixPath1, sixPath2, sixPath3, sixPath4, sixPath5, sixPath6, sixPath7}

def sixLong : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}}

def sixShort : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {3, 4, 5}, {2, 4, 5}}

def sixMultiplicity (C : Finset (Finset (Fin 6))) (X : Finset (Fin 6)) : ℕ :=
  (sixPatterns.filter fun s => X.image s.symm ∈ C).card

theorem sixPatterns_card : sixPatterns.card = 8 := by decide +kernel

theorem sixLong_size : sixLong ⊆ sixTriples ∧ sixLong.card = 6 := by decide +kernel

theorem sixShort_size : sixShort ⊆ sixTriples ∧ sixShort.card = 4 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem sixLong_odd : ∀ X ∈ sixTriples, sixMultiplicity sixLong X % 2 = 1 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem sixShort_odd : ∀ X ∈ sixTriples, sixMultiplicity sixShort X % 2 = 1 := by
  decide +kernel

end GraphMatroidUltimate
