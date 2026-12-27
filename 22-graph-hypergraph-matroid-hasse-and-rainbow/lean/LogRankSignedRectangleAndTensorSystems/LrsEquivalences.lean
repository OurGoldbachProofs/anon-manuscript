import LogRankSignedRectangleAndTensorSystems.LrsNisanWigderson
import LogRankSignedRectangleAndTensorSystems.LrsComplement
import LogRankSignedRectangleAndTensorSystems.LrsPigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

theorem protocol_to_partition (h : RankToProtocol) : RankToPartition := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun M hb => (nrr_le_chi M).trans ((chi_le_power hb).trans
    (Nat.pow_le_pow_right (by decide) (hk M hb)))⟩

theorem partition_to_large (h : RankToPartition) : RankToLarge := by
  obtain ⟨k,hk⟩ := h
  refine ⟨3*k+1,fun M hb => chi_large hb ?_⟩
  exact chi_budget ((hk M hb).trans (Nat.pow_le_pow_right (by decide) (same_budget _ k)))
    _ ((hk _ (flip_binary hb)).trans (Nat.pow_le_pow_right (by decide) (flip_budget M k)))

theorem protocol_iff_large : RankToProtocol ↔ RankToLarge :=
  ⟨partition_to_large ∘ protocol_to_partition, large_to_protocol⟩

theorem protocol_iff_partition : RankToProtocol ↔ RankToPartition :=
  ⟨protocol_to_partition, large_to_protocol ∘ partition_to_large⟩

theorem protocol_iff_signed : RankToProtocol ↔ SignedToPartition :=
  protocol_iff_partition.trans hls_partition_equivalence

theorem protocol_iff_cross : RankToProtocol ↔ TwoLevelCross :=
  protocol_iff_large.trans hls_cross_equivalence

theorem signed_iff_adjacent : SignedToPartition ↔ AdjacentCross :=
  protocol_iff_signed.symm.trans (protocol_iff_large.trans hls_adjacent_equivalence)

end LogRankSignedRectangleAndTensorSystems
