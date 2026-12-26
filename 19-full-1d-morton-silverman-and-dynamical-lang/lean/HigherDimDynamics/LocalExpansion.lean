import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.LocalExpansion

variable {X R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The labels index the simple roots in the reduced zero fibre.
The cost is the weighted logarithm of the local distance on distinct points. -/
structure LocalData (X R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : ℕ) where
  distLog : ℕ → X → X → R
  digit : X → ℕ → Fin b
  gain : R
  lower : R
  upper : R
  productFormula : ∀ x y, x ≠ y → lower ≤ distLog 0 x y
  terminal : ∀ i x y, x ≠ y → distLog i x y ≤ upper

/-- Distinct initial points can coalesce. On a matched branch the
separation persists to the next time. -/
def BranchStep {b : ℕ} (a : LocalData X R b) (L : ℕ) : Prop :=
  ∀ i < L, ∀ x y, x ≠ y → (∀ j ≤ i, a.digit x j = a.digit y j) →
    a.distLog i x y + a.gain ≤ a.distLog (i+1) x y

theorem telescope {b L : ℕ} {a : LocalData X R b} {x y : X}
    (ne : x ≠ y) (step : BranchStep a L)
    (same : ∀ i < L, a.digit x i = a.digit y i) :
    a.lower + (L : R) * a.gain ≤ a.distLog L x y := by
  induction L with
  | zero => simpa using a.productFormula x y ne
  | succ L ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      (fun i hi => same i (Nat.lt_succ_of_lt hi))
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (add_le_add_left h _).trans (step L (Nat.lt_succ_self _) x y ne
      (fun j hj => same j (Nat.lt_succ_of_le hj)))

theorem countByWords [Fintype X] {b L : ℕ} (a : LocalData X R b)
    (step : BranchStep a L) (gap : a.upper < a.lower + (L : R) * a.gain) :
    Fintype.card X ≤ b ^ L := by
  let word : X → Fin L → Fin b := fun x i => a.digit x i.val
  have hi : Function.Injective word := by
    intro x y h
    by_contra ne
    have hc := telescope ne step (fun i hi => congrFun h ⟨i,hi⟩)
    exact (not_lt_of_ge (hc.trans (a.terminal L x y ne))) gap
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective word hi

def depth (d B : ℕ) : ℕ := B / (d - 1) + 1

theorem leastDepth {d B : ℕ} (hd : 2 ≤ d) :
    B < depth d B * (d-1) ∧ (depth d B - 1) * (d-1) ≤ B := by
  unfold depth
  constructor
  · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d-1)).mp (Nat.lt_succ_self _)
  · rw [Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.mul_div_le _ _

theorem dominance {d B : ℕ} (hd : 2 ≤ d) {w H loss : R}
    (hw : 0 ≤ w) (large : loss < w) (mass : H ≤ (B : R) * w) :
    H + loss < (depth d B : R) * ((↑(d-1 : ℕ) : R) * w) := by
  have h : B+1 ≤ depth d B * (d-1) := (leastDepth hd).1
  have hc : (B : R) + 1 ≤ (depth d B : R) * (↑(d-1 : ℕ) : R) := by exact_mod_cast h
  rw [← mul_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hc hw)
  rw [add_mul, one_mul]
  exact add_lt_add_of_le_of_lt mass large

theorem localBound [Fintype X] {N d B : ℕ} (hd : 2 ≤ d)
    (a : LocalData X R (d^N)) {H w loss : R}
    (step : BranchStep a (depth d B)) (hw : 0 ≤ w) (large : loss < w)
    (mass : H ≤ (B : R) * w) (gain : a.gain = (↑(d-1 : ℕ) : R) * w)
    (outside : a.upper - a.lower ≤ H + loss) :
    Fintype.card X ≤ d ^ (N * depth d B) := by
  rw [pow_mul]
  apply countByWords a step
  rw [gain]
  have h := dominance hd hw large mass
  linarith only [outside, h]

#print axioms telescope
#print axioms countByWords
#print axioms leastDepth
#print axioms dominance
#print axioms localBound
end HigherDimDynamics.LocalExpansion
