import PoissonMaster.EventBridge
import PoissonMaster.StateMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

set_option maxRecDepth 14000

namespace PoissonMaster.SOS.Joint
open EventMoments

def variance : List ℚ := [1/2,3/2,1]

theorem raw_products : covered totals keys = true := by decide +kernel
theorem raw_costs : costs keys variance (16*unit^2) (7/(16*unit^2)) = true := by decide +kernel

theorem joint_extract {b k p : ℚ} (h : Certificate b k p) (hb : 0 < b) :
    ∃ (n : ℕ) (sh : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram),
      test b k n sh u o d gs = true ∧ p = n/10^7 ∧
      ∀ (L : Law) (q : ℝ), (ledger k sh u o d).jointStates k keys variance L q →
        (ledger k sh u o d).formula b k L → (p:ℝ) < q := by
  obtain ⟨n,sh,u,o,d,gs,a,r,win⟩ := event_extract h hb
  refine ⟨n,sh,u,o,d,gs,a,r,fun L q hs => win L q ?_⟩
  exact (ledger k sh u o d).of_states k keys variance L q raw_products raw_costs hs

end PoissonMaster.SOS.Joint

namespace PoissonMaster.MultiPacket.Events
open EventMoments

def variance : List ℚ := [9/32,5/8,63/128,81/128,99/128,1]

theorem raw_products : covered labels keys = true := by decide +kernel
theorem raw_costs : costs keys variance (scale^2) (2/(scale:ℚ)^2) = true := by decide +kernel

theorem of_joint (k : ℚ) (sh : Vec) (u o : Row) (d : ℤ) (L : Law) (q : ℝ)
    (hs : (ledger k sh u o d).jointStates k keys variance L q) :
    (ledger k sh u o d).hypothesis k L q :=
  (ledger k sh u o d).of_states k keys variance L q raw_products raw_costs hs

end PoissonMaster.MultiPacket.Events
