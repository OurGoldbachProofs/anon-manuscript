import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Finset

/-- Applied to the meromorphic continuation supplied by the analytic input. -/
def GRH (zeta : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → zeta s = 0 → s.re = 1 / 2

def classMass (C : ℕ → Prop) (t : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ range (⌊t⌋₊ + 1), if Nat.Prime p ∧ C p then Real.log p else 0

/-- Endpoint error estimate after removing prime powers and excluded primes.
The scaling factor is the reciprocal of the class density. -/
def ChebotarevShortWindow (zeta : ℂ → ℂ) (C : ℕ → Prop) (scale N X H : ℝ) : Prop :=
  GRH zeta → ∀ t ∈ Set.Icc (X / 2) X,
    |scale * classMass C t - t| ≤ H * Real.sqrt X * Real.log (2*N*X)^2

theorem mass_constant {C : ℕ → Prop} {X : ℝ} (hX : 0 < X)
    (h : ¬ ∃ p : ℕ, Nat.Prime p ∧ C p ∧ X / 2 < p ∧ (p : ℝ) ≤ X) :
    classMass C (X / 2) = classMass C X := by
  classical
  unfold classMass
  apply sum_subset
  · exact range_mono (Nat.succ_le_succ (Nat.floor_mono (by linarith : X/2 ≤ X)))
  intro p hp hn
  rw [mem_range, Nat.lt_succ_iff] at hp hn
  apply ite_eq_right
  rintro ⟨pp, cp⟩
  exact h ⟨p, pp, cp, lt_of_not_ge (fun e => hn (Nat.le_floor e)),
    (Nat.le_floor_iff hX.le).mp hp⟩

theorem short_prime {C : ℕ → Prop} {zeta : ℂ → ℂ} {scale N X H : ℝ}
    (rh : GRH zeta) (est : ChebotarevShortWindow zeta C scale N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    ∃ p : ℕ, Nat.Prime p ∧ C p ∧ X / 2 < p ∧ (p : ℝ) ≤ X := by
  by_contra h
  have h₁ := (abs_le.mp (est rh (X/2) ⟨le_rfl, by linarith⟩)).2
  have h₂ := (abs_le.mp (est rh X ⟨by linarith, le_rfl⟩)).1
  rw [mass_constant hX h] at h₁
  have hl : X ≤ 4*H * Real.log (2*N*X)^2 * Real.sqrt X := by linarith
  have hs := Real.sq_sqrt hX.le
  have ht : Real.sqrt X ≤ 4*H * Real.log (2*N*X)^2 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hX)
    rwa [← sq, hs]
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg X) ht 2
  rw [hs, mul_pow, ← pow_mul] at hb
  exact (not_lt_of_ge hb) size

end OddPrimeSelmerLifting
