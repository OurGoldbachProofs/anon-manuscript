import OddPrimeSelmerLifting.Descent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

open Finset

/-- The finite sum uses target over source. The real dimension is
subtracted, whereas the global source kernel dimension is added. -/
def CasselsRatio (c d e e' realKer : ℕ) {I : Type} (T : Finset I) (v : I → ℤ) : Prop :=
  (c : ℤ) - d = (e : ℤ) - e' - realKer + ∑ i ∈ T, v i

theorem ratio_wall {c d e e' r : ℕ} {τ : ℤ}
    (rat : (c : ℤ)-d = τ+e-e') (goal : c+d = r+(e+e')) :
    - (r : ℤ) - 2*e ≤ τ ∧ τ ≤ r+2*e' ∧ ∃ z : ℤ, τ = r+2*z := by
  exact ⟨by omega, by omega, (e' : ℤ)-d, by omega⟩

theorem accumulated {I : Type} {T : Finset I} {v : I → ℤ} {c d k f : ℕ}
    (ones : ∀ i ∈ T, v i = 1) (rest : ℤ) (loss : - (k : ℤ) ≤ rest)
    (rat : (c : ℤ)-d = rest + ∑ i ∈ T, v i) (ct : CasselsTate c d 0 0 0 f) :
    T.card ≤ c+k ∧ T.card ≤ f+k := by
  rw [sum_congr rfl ones, sum_const, nsmul_eq_mul, mul_one] at rat
  obtain ⟨_,_,_⟩ := ct
  omega

theorem rank_criterion {c d U C R r : ℕ} {τ : ℤ}
    (nullity : d+R = U+C) (rat : (c : ℤ)-d = τ) :
    c+d = r ↔ 2*((U : ℤ)+C-R) + τ = r := by omega

theorem low_target {c d U C R r : ℕ} {τ : ℤ} (low : r ≤ 1)
    (nullity : d+R = U+C) (rat : (c : ℤ)-d = τ) :
    c+d = r ↔ (τ = r ∧ R = U+C) ∨ (τ = -(r : ℤ) ∧ R+r = U+C) := by omega

theorem imbalance {c d f : ℕ} {τ : ℤ} (rat : (c : ℤ)-d = τ)
    (ct : CasselsTate c d 0 0 0 f) : τ ≤ f ∧ -τ ≤ (c : ℤ)+d := by
  obtain ⟨_,_,_⟩ := ct
  omega

/-- On the minimal-rank locus a jump in the sum is measured by the
alternating rank plus the primary torsion in the Tate--Shafarevich group. -/
theorem residual {c d r f s t : ℕ} (ct : CasselsTate c d 0 0 0 f)
    (kum : Kummer 0 f r s t) : ∃ u, 2*u ≤ d ∧ c+d = r+s+2*u := by
  obtain ⟨u,h,e⟩ := ct
  exact ⟨u,h,by unfold Kummer at kum; omega⟩

end OddPrimeSelmerLifting.GenusZero
