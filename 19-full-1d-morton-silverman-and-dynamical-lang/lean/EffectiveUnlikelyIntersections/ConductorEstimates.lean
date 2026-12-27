import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.ConductorEstimates

/-- The hypotheses are stated after clearing all denominators. -/
def OrderFormula (h₀ h u raw : ℕ) : Prop :=
  h * u = h₀ * raw

def FundamentalEstimate (q h₀ : ℕ) : Prop :=
  q ≤ (320*h₀)^4

def OrderEstimate (D h : ℕ) : Prop :=
  D ≤ 4*(1000*h)^4

theorem odd_local (p : ℕ) (hp : 3 ≤ p) : p ≤ (p-1)^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 3 + k - 1 = 2 + k by omega]
  nlinarith

theorem twice_local (p e : ℕ) (hp : 3 ≤ p) :
    p^(e+1) ≤ (p^e * (p-1))^2 := by
  rw [pow_succ, mul_pow]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (odd_local p hp)

theorem ramified_two (e : ℕ) : 2^(e+1) ≤ 2 * (2^e)^2 := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem append_factor {f φ r k : ℕ} (a : f ≤ 2*φ^2) (b : r ≤ k^2) :
    f*r ≤ 2*(φ*k)^2 := by
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul a b

theorem raw_lower {u h h₀ raw φ : ℕ}
    (hu : u ≤ 3) (hr : φ ≤ raw) (eq : OrderFormula h₀ h u raw) :
    320 * h₀ * φ ≤ 1000 * h := by
  calc
    _ = 320 * (h₀ * φ) := Nat.mul_assoc _ _ _
    _ ≤ 320 * (h₀ * raw) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = 320 * (h * u) := congrArg (320 * ·) (Eq.symm eq)
    _ ≤ 320 * (h * 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ ≤ 1000 * h := by omega

theorem all_orders {q f h h₀ u raw φ : ℕ}
    (fund : FundamentalEstimate q h₀)
    (hu : u ≤ 3) (hr : φ ≤ raw) (ht : f ≤ 2*φ^2)
    (eq : OrderFormula h₀ h u raw) : OrderEstimate (q*f^2) h := by
  unfold OrderEstimate
  calc
    _ ≤ (320*h₀)^4 * (2*φ^2)^2 := Nat.mul_le_mul fund (Nat.pow_le_pow_left ht 2)
    _ = 4 * (320*h₀*φ)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (raw_lower hu hr eq) 4)

theorem small_fundamental {q h₀ : ℕ} (qsmall : q ≤ 10^10) (hp : 1 ≤ h₀) :
    FundamentalEstimate q h₀ := by
  refine qsmall.trans (le_trans (b := (320*1)^4) (by decide) ?_)
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) _

theorem unit_correction :
    OrderFormula 1 1 3 3 ∧ ¬OrderFormula 1 1 1 3 ∧
    OrderFormula 1 1 2 2 ∧ ¬OrderFormula 1 1 1 2 := by
  unfold OrderFormula
  decide

end EffectiveUnlikelyIntersections.ConductorEstimates

#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.odd_local
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.twice_local
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.ramified_two
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.append_factor
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.raw_lower
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.all_orders
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.small_fundamental
#print axioms EffectiveUnlikelyIntersections.ConductorEstimates.unit_correction
