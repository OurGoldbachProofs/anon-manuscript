import LogRankSignedRectangleAndTensorSystems.LrsRowCode
import LogRankSignedRectangleAndTensorSystems.LrsRankRecursion
import LogRankSignedRectangleAndTensorSystems.LrsSIntersection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {t : ℕ}

theorem nisan_wigderson (h : Binary M) (large : Hereditary M t) :
    D M ≤ 2 + Nat.clog 2 M.rank * (2*t + 2*(Nat.clog 2 M.rank+2)) := by
  apply compress_protocol h
  intro A B size
  exact dyadic_protocol h large _ ((block_le M A B).trans
    (Nat.le_pow_clog (by decide) _)) size

theorem nisan_wigderson_absorb (h : Binary M) (large : Hereditary M t)
    (ht : Nat.clog 2 M.rank ≤ t) :
    D M ≤ 2 + Nat.clog 2 M.rank * (4*t+4) := by
  apply (nisan_wigderson h large).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem nw_constant (v : Bool) (e : ∀ i j, M i j = digit v) : D M = 0 :=
  Nat.eq_zero_of_le_zero (D_le (Can.constant v (fun i _ j _ => e i j)))

theorem nw_rank_one (h : Binary M) (hr : M.rank ≤ 1) : D M ≤ 2 :=
  (D_linear h).trans (Nat.succ_le_succ hr)

def RankToProtocol : Prop :=
  ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (N : Matrix I J ℝ),
    Binary N → D N ≤ polyLogBits k N.rank

theorem log_budget (r k : ℕ) :
    2 + Nat.clog 2 r * (2*polyLogBits k r + 2*(Nat.clog 2 r+2)) ≤
      polyLogBits (k+5) r := by
  unfold polyLogBits
  let m := Nat.clog 2 r
  change 2 + m * (2*(m+2)^k + 2*(m+2)) ≤ (m+2)^(k+5)
  rw [pow_add]
  have hp : 1 ≤ (m+2)^k := Nat.one_le_pow _ _ (by omega)
  have he : 2 + m * (2*(m+2)^k + 2*(m+2)) ≤ (m+2)^k * (2 + m*(2+2*(m+2))) := by
    nlinarith only [hp, Nat.mul_le_mul_left (m*(2*(m+2))) hp]
  apply he.trans
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),
    Nat.zero_le (m^5)]

theorem large_to_protocol (h : RankToLarge) : RankToProtocol := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+5,fun N hb => ?_⟩
  apply le_trans _ (log_budget _ _)
  apply nisan_wigderson hb
  intro a b
  exact large_increase (hk (block N a b) (fun i j => hb i.val j.val))
    (polyLogBits_mono _ (block_le _ _ _))

end LogRankSignedRectangleAndTensorSystems
