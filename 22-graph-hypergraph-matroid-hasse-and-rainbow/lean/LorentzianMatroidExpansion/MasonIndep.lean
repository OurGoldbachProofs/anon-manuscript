module
public import LorentzianMatroidExpansion.PolarTables
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Option

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I]

/-- Ordinary coordinates form a squarefree independent set. -/
def Eligible (M : Matroid I) (s : Multiset (Option I)) : Prop :=
  (s.filterMap id).Nodup ∧ M.Indep (↑(s.filterMap id).toFinset : Set I)

open scoped Classical in
/-- The homogenizing coordinate may repeat. Its factorial converts ordinary
unit coefficients to entries of the derivative table. -/
def indepTable (M : Matroid I) : Table (Option I) := fun s =>
  if Eligible M s then ((s.count none).factorial : ℝ) else 0

theorem indepTable_pos (M : Matroid I) (s : Multiset (Option I)) :
    0 < indepTable M s ↔ Eligible M s := by
  classical
  unfold indepTable
  split
  · have h : 0 < ((s.count none).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp_all
  · simp_all

theorem indepTable_nn (M : Matroid I) : NN (indepTable M) := by
  intro s
  unfold indepTable
  split <;> positivity

end LorentzianMatroidExpansion
