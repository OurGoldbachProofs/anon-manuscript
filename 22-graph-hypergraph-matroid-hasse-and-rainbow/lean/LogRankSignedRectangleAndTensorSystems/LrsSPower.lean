import LogRankSignedRectangleAndTensorSystems.LrsSTensor
import LogRankSignedRectangleAndTensorSystems.LrsSHls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {n : ℕ}

theorem zero_power_tile (M : Matrix X Y ℝ) : HasSumTiles (tensorPower M 0) 1 := by
  refine ⟨fun _ => Set.univ,fun _ => Set.univ,?_⟩
  ext x y
  simp [tensorPower, Matrix.sum_apply, tile_apply, bit_of_mem (Set.mem_univ _)]

theorem binary_power (h : Binary M) (k : ℕ) : Binary (tensorPower M k) := by
  induction k with
  | zero =>
    intro x y
    right
    simp [tensorPower]
  | succ k ih =>
    rw [tensor_succ]
    exact fun _ _ => kron_binary h ih _ _

theorem signed_power (h : HasSignedTiles M n) (k : ℕ) :
    HasSignedTiles (tensorPower M k) (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact signed_of_sumTiles (zero_power_tile M)
  | succ k ih =>
    rw [tensor_succ, pow_succ']
    exact signed_restrict (signed_product h ih) _ _

theorem positive_power (h : HasSumTiles M n) (k : ℕ) :
    HasSumTiles (tensorPower M k) (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact zero_power_tile M
  | succ k ih =>
    rw [tensor_succ, pow_succ']
    exact positive_restrict (positive_product h ih) _ _

theorem power_sandwich [Fintype X] [Fintype Y] (h : Binary M) (k : ℕ) :
    M.rank ^ k ≤ srr (tensorPower M k) ∧
    srr (tensorPower M k) ≤ srr M ^ k ∧
    srr (tensorPower M k) ≤ nrr (tensorPower M k) ∧
    nrr (tensorPower M k) ≤ nrr M ^ k :=
  ⟨(rank_tensorPower M k).symm.le.trans (rank_le_srr (binary_power h k)),
    srr_le (signed_power (srr_spec h) k), srr_le_nrr (binary_power h k),
    nrr_le (positive_power (nrr_spec h) k)⟩

-- The overhead in the signed upper bound grows only linearly in the
-- number of copies for fixed rank.
theorem hls_power [Fintype X] [Fintype Y] (h : Binary M) (k : ℕ) :
    srr (tensorPower M k) ≤ 4 * (k * Nat.clog 2 M.rank + 1) * M.rank ^ k := by
  apply (hls_signed_bound (binary_power h k)).trans
  rw [rank_tensorPower, hlsCost]
  have hc : Nat.clog 2 (M.rank ^ k) ≤ k * Nat.clog 2 M.rank := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  omega

theorem exact_positive_power [Fintype X] [Fintype Y] (h : Binary M) (k : ℕ)
    (he : nrr M = M.rank) :
    nrr (tensorPower M k) = M.rank ^ k ∧ srr (tensorPower M k) = M.rank ^ k := by
  obtain ⟨ha,_,hb,hc⟩ := power_sandwich h k
  rw [he] at hc
  exact ⟨le_antisymm hc (ha.trans hb), le_antisymm (hb.trans hc) ha⟩

end LogRankSignedRectangleAndTensorSystems
