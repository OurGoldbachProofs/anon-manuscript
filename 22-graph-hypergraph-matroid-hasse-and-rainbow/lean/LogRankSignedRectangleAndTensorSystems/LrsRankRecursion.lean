import LogRankSignedRectangleAndTensorSystems.LrsHalving
import LogRankSignedRectangleAndTensorSystems.LrsRemoval
import LogRankSignedRectangleAndTensorSystems.LrsRowCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {A : Finset X} {B : Finset Y} {k t : ℕ}

-- All submatrices include restrictions with repeated rows or columns.
def Hereditary (M : Matrix X Y ℝ) (t : ℕ) : Prop :=
  ∀ a : Finset X, ∀ b : Finset Y, Large (block M a b) t

theorem dyadic_protocol (h : Binary M) (large : Hereditary M t)
    (m : ℕ) (hr : (block M A B).rank ≤ 2^m)
    (hs : A.card*B.card < 2^(2^k)) :
    Can M A B (2 + m*(2*t+2*k)) := by
  induction m generalizing A B with
  | zero =>
    rw [pow_zero] at hr
    exact (block_linear h).mono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega)
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc, ← add_assoc]
    apply balanced_phase hs
    intro a ha b hb
    apply one_removal ((block_mono M ha hb).trans hr) (large a b)
    intro u hu v hv rank
    apply ih
    · rw [pow_succ] at rank
      omega
    · exact (Nat.mul_le_mul (Finset.card_le_card (hu.trans ha))
        (Finset.card_le_card (hv.trans hb))).trans_lt hs

end LogRankSignedRectangleAndTensorSystems
