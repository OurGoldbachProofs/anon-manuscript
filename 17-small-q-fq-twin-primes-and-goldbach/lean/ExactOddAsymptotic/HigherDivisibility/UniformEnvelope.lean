import ExactOddAsymptotic.HigherDivisibility.FieldLedger
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

open Finset

/-- Rational approximations to the discrepancy, multiplied by the common
quadrature denominator. The target type records admissible slopes and shifts. -/
def UniformBound (T : ℕ → Type) (score : ∀ n, T n → ℚ) (b : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : T n, |score n t| ≤ b + ε

/-- A finite expansion after multiplying all quantities by the same scale.
The first three signed terms are the normalization and compression error,
the reweighting term and the sums removed by local estimates. -/
structure Expansion (ι : Type) where
  cells : Finset ι
  normal : ℚ
  reweight : ℚ
  removed : ℚ
  value : ι → ℚ
  layered : ι → ℚ
  abel : ι → ℚ
  tail : ι → ℚ

def mass {ι : Type} (e : Expansion ι) : ℚ :=
  ∑ i ∈ e.cells, min (e.layered i) (e.abel i)

structure LocalBounds {ι : Type} (e : Expansion ι) (x η : ℚ) : Prop where
  identity : x = e.normal + e.reweight + e.removed + ∑ i ∈ e.cells, e.value i
  normal : |e.normal| ≤ η
  reweight : |e.reweight| ≤ η
  removed : |e.removed| ≤ η
  first : ∀ i ∈ e.cells, |e.value i| ≤ e.layered i + e.tail i
  second : ∀ i ∈ e.cells, |e.value i| ≤ e.abel i + e.tail i
  totalTail : ∑ i ∈ e.cells, e.tail i ≤ η

theorem sum_local {ι : Type} {e : Expansion ι} {x η : ℚ} (h : LocalBounds e x η) :
    |x| ≤ mass e + 4*η := by
  have a : |∑ i ∈ e.cells, e.value i| ≤ mass e + η := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ i ∈ e.cells, (min (e.layered i) (e.abel i) + e.tail i)) ?_ ?_
    · apply sum_le_sum
      intro i hi
      rw [← min_add_add_right]
      exact le_min (h.first i hi) (h.second i hi)
    · rw [sum_add_distrib]
      exact add_le_add le_rfl h.totalTail
  rw [h.identity]
  linarith only [abs_add_le (e.normal + e.reweight + e.removed)
    (∑ i ∈ e.cells, e.value i), abs_add_le (e.normal + e.reweight) e.removed,
    abs_add_le e.normal e.reweight, h.normal, h.reweight, h.removed, a]

/-- The margin index precedes the reciprocal roughness and the degree.
The numeric premise concerns only unsigned cell envelopes. -/
structure MeshInputs (a : Entry) (T : ℕ → Type) (ι : Type) (score : ∀ n, T n → ℚ) where
  grid : ℕ → ℕ → ∀ n, T n → Expansion ι
  localEstimates : ∀ η : ℚ, 0 < η → ∃ j₀, ∀ j ≥ j₀, ∃ k₀, ∀ k ≥ k₀,
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : T n, LocalBounds (grid j k n t) (score n t) η
  quadrature : ∀ j k n t, mass (grid j k n t) ≤ a.numerator

theorem common_scale {a : Entry} (ha : a ∈ ledger) :
    (a.numerator : ℚ) ≤ a.units * (denominator : ℚ) / 10^9 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^9)]
  exact_mod_cast (rounding_for ha).1

theorem uniform_field {T : ℕ → Type} {ι : Type} {score : ∀ n, T n → ℚ} {a : Entry}
    (ha : a ∈ ledger) (I : MeshInputs a T ι score) :
    UniformBound T score (a.units * (denominator : ℚ) / 10^9) := by
  intro ε hε
  obtain ⟨j, hj⟩ := I.localEstimates (ε/4) (by linarith)
  obtain ⟨k, hk⟩ := hj j le_rfl
  obtain ⟨N, hN⟩ := hk k le_rfl
  refine ⟨N, fun n hn t => ?_⟩
  linarith only [sum_local (hN n hn t), I.quadrature j k n t, common_scale ha]

end ExactOddAsymptotic.HigherDivisibility
