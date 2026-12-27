module
public import LorentzianMatroidExpansion.WalkHeat
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Walk.WeightWall

def spin (x : Fin 4) : ℝ := if x.val < 2 then 1 else -1

def mode (s : List (Fin 4)) := (s.map spin).sum

theorem mode_symm : Symmetric mode := fun _ _ h => (h.map spin).sum_eq

open scoped Classical in
def weight (s : List (Fin 4)) : ℝ :=
  if s.length = 0 then 1 else if s.length = 1 then 1/4 else
  if s.Nodup then (if mode s = 0 then 1/20 else 3/20) else 0

/-- All six bases of the uniform rank-two matroid occur.
Pairs within either block have triple the mass of a crossing pair. -/
def bad : Law (Fin 4) 2 where
  w := weight
  nn s := by unfold weight; split_ifs <;> norm_num
  perm h := by simp only [weight, h.length_eq, h.nodup_iff, mode_symm h]
  root := by simp [weight]
  balance s hs := by
    cases s with
    | nil => norm_num [weight, Fin.sum_univ_succ]
    | cons x s =>
      have h : s = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hs
        omega
      subst s
      fin_cases x <;> norm_num [weight, mode, spin, Fin.sum_univ_succ]

theorem support (x y : Fin 4) : 0 < bad.w [x,y] ↔ x ≠ y := by
  by_cases h : x = y
  · simp [bad, weight, h]
  simp [bad, weight, h]
  split <;> norm_num

theorem down_mode (x : Fin 4) : bad.down mode [x] = 6/5 * spin x := by
  fin_cases x <;> norm_num [Law.down, bad, weight, mode, spin, Fin.sum_univ_succ]

theorem mode_eigen (x y : Fin 4) : bad.heat mode [x,y] = 3/5 * mode [x,y] := by
  simp only [Law.heat, deletions_cons, deletions_nil, down_mode, List.length_cons, List.length_nil, mode,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem mode_zero : bad.mean 2 mode = 0 := by
  norm_num [Law.mean, layer_succ, layer_base, bad, weight, mode, spin, Fin.sum_univ_succ]

theorem mode_norm : bad.normSq 2 mode = 12/5 := by
  norm_num [Law.normSq, layer_succ, layer_base, bad, weight, mode, spin, Fin.sum_univ_succ]

theorem fail_gap :
    bad.mean 2 mode = 0 ∧ bad.normSq 2 mode / 2 < bad.dot 2 mode (bad.heat mode) := by
  refine ⟨mode_zero, ?_⟩
  have h : bad.dot 2 mode (bad.heat mode) = 3/5 * bad.normSq 2 mode := by
    rw [Law.normSq, ← layer_mul]
    apply layer_eq
    intro s hs
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hs
    rw [mode_eigen]
    ring
  rw [h, mode_norm]
  norm_num

end LorentzianMatroidExpansion.Walk.WeightWall
