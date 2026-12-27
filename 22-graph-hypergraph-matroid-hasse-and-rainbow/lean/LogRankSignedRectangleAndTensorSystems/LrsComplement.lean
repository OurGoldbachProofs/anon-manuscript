import LogRankSignedRectangleAndTensorSystems.LrsPartition
import LogRankSignedRectangleAndTensorSystems.LrsSFactor
import LogRankSignedRectangleAndTensorSystems.LrsSQuasi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem flip_rank (M : Matrix X Y ℝ) : (flipTable M).rank ≤ M.rank + 1 := by
  obtain ⟨C,B,e⟩ := (rank_factor M).1
  let P : Matrix X (Option (Fin M.rank)) ℝ := Matrix.of fun i k =>
    Option.elim k 1 (fun j => -C i j)
  let Q : Matrix (Option (Fin M.rank)) Y ℝ := Matrix.of fun k j =>
    Option.elim k 1 (fun i => B i j)
  have he : flipTable M = P * Q := by
    ext i j
    change 1 - M i j = _
    have eq : M i j = (C * B) i j := congrArg (fun N : Matrix X Y ℝ => N i j) e
    simp [eq, P, Q, Matrix.mul_apply, Fintype.sum_option, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [he]
  exact (Matrix.rank_mul_le_left P Q).trans ((Matrix.rank_le_card_width _).trans_eq (by simp))

theorem flip_budget (M : Matrix X Y ℝ) (k : ℕ) :
    polyLogBits k (flipTable M).rank ≤ polyLogBits (3*k) M.rank := by
  apply polyLogBits_scale
  nlinarith only [flip_rank M]

theorem same_budget (r k : ℕ) : polyLogBits k r ≤ polyLogBits (3*k) r := by
  apply polyLogBits_scale
  nlinarith only [Nat.zero_le r]

theorem chi_budget {r s t : ℕ} (h : s ≤ 2^polyLogBits r t) (g : ℕ)
    (hg : g ≤ 2^polyLogBits r t) : s + g ≤ 2 ^ polyLogBits (r+1) t := by
  apply (Nat.add_le_add h hg).trans
  rw [← mul_two, ← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  unfold polyLogBits
  rw [pow_succ]
  have hp : 1 ≤ (Nat.clog 2 t + 2)^r := Nat.one_le_pow _ _ (by omega)
  nlinarith only [hp,Nat.zero_le ((Nat.clog 2 t + 2)^r * Nat.clog 2 t)]

end LogRankSignedRectangleAndTensorSystems
