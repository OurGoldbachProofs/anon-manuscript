import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSupply
import CaccettaHaggkvistFlagAlgebraSystems.ChcGram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Five

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem three_sum (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical p q A s)
    {x : V} (hx : x ∈ s) (y z : V) (c e f h : Mark) :
    0 ≤ ∑ u ∈ s, threePart (mark A x y) (mark A x z) c (mark A x u)
      e f (mark A y u) h (mark A z u) := by
  by_cases ha : mark A x y = .back ∧ mark A x z = .back
  · simp only [threePart, ha, and_self, ↓reduceIte, ← Finset.mul_sum]
    have hz := (back_iff ho).mp ha.2
    exact mul_nonneg (Int.natCast_nonneg _) (four_supply ho ht hc hx
      ((back_iff ho).mp ha.1) hz hz)
  · simp [threePart,ha]

theorem four_sum (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical p q A s)
    {x : V} (hx : x ∈ s) (y z v : V) (e f h : Mark) :
    0 ≤ ∑ u ∈ s, fourPart (mark A x y) (mark A x z) (mark A x v) (mark A x u)
      e f (mark A y u) h (mark A z u) (mark A v u) := by
  by_cases ha : mark A x y = .back ∧ mark A x z = .back ∧ mark A x v = .back
  · simp only [fourPart, ha, and_self, ↓reduceIte, ← Finset.mul_sum]
    exact mul_nonneg (Int.natCast_nonneg _) (four_supply ho ht hc hx
      ((back_iff ho).mp ha.1) ((back_iff ho).mp ha.2.1) ((back_iff ho).mp ha.2.2))
  · simp [fourPart,ha]

theorem dot_sum (s : Finset V) (A : V → V → Prop) (x y z : V) (vs : List Row) :
    0 ≤ ∑ v ∈ s, ∑ u ∈ s, dot (mark A x v) (mark A y v) (mark A z v)
      (mark A x u) (mark A y u) (mark A z u) vs := by
  induction vs with
  | nil => simp [dot]
  | cons head tail ih =>
    simp only [dot, Finset.sum_add_distrib]
    exact add_nonneg (rank_one s (fun v => head (mark A x v) (mark A y v) (mark A z v))) ih

theorem local_sum (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical p q A s)
    {x : V} (hx : x ∈ s) (y z : V) :
    0 ≤ ∑ v ∈ s, ∑ u ∈ s,
      score (mark A x y) (mark A x z) (mark A x v) (mark A x u)
        (mark A y z) (mark A y v) (mark A y u) (mark A z v) (mark A z u) (mark A v u) := by
  simp only [score, Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => degree_sum hc.2.1 hx _ _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ => three_sum ho ht hc hx _ _ _ _ _ _))
    (Finset.sum_nonneg fun _ _ => four_sum ho ht hc hx _ _ _ _ _ _)) ?_
  simp only [← Finset.mul_sum]
  exact mul_nonneg q_pos.le (dot_sum _ _ _ _ _ _)

end Five

end Chc
