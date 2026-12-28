import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def turn (M s a : ℕ) : ℕ := if s+a < M then s+a else s+a-M

def unturn (M a b : ℕ) : ℕ := if a ≤ b then b-a else M+b-a

theorem turn_lt {M s a : ℕ} (hs : s < M) (ha : a < M) : turn M s a < M := by
  unfold turn
  split <;> omega

theorem unturn_lt {M a b : ℕ} (ha : a < M) (hb : b < M) : unturn M a b < M := by
  unfold unturn
  split <;> omega

theorem turn_unturn {M a b : ℕ} (ha : a < M) (hb : b < M) :
    turn M (unturn M a b) a = b := by unfold turn unturn; split_ifs <;> omega

theorem unturn_turn {M s a : ℕ} (ha : a < M) (hs : s < M) :
    unturn M a (turn M s a) = s := by unfold turn unturn; split_ifs <;> omega

theorem turn_cancel {M s a b : ℕ} (ha : a < M) (hb : b < M)
    (e : turn M s a = turn M s b) : a = b := by unfold turn at e; split_ifs at e <;> omega

theorem unturn_cancel {M a b c : ℕ} (ha : a < M) (hb : b < M) (hc : c < M)
    (e : unturn M a b = unturn M a c) : b = c := by unfold unturn at e; split_ifs at e <;> omega

theorem unturn_forward {M s a b : ℕ} (hab : a ≤ b) (hb : b < M) :
    unturn M (turn M s a) (turn M s b) = b-a := by
  unfold unturn turn
  split_ifs <;> omega

theorem unturn_reverse {M a b : ℕ} (ha : a < M) (hb : b < M) (e : a ≠ b) :
    unturn M a b + unturn M b a = M := by unfold unturn; split_ifs <;> omega

end GracefulTreeLabelingAndDecompositions
