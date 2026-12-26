import PoissonMaster.StateBridge
import PoissonMaster.MultiPacket.ReflectionBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.MultiPacket.Events
open EventMoments

theorem soHalf_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100, 62, 36, 26, 26, 13] soHalf.center soHalf.shapes 36230570352810).jointStates (2) keys variance L q)
    (hf : (ledger (2) [100, 62, 36, 26, 26, 13] soHalf.center soHalf.shapes 36230570352810).formula (1/2) (2) L) :
    ((2615000/10^8:ℚ):ℝ) < q :=
  (comparison soHalf.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

theorem soTwo_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100, 150, 110] soTwo.center soTwo.shapes 21133880208166).jointStates (2) keys variance L q)
    (hf : (ledger (2) [100, 150, 110] soTwo.center soTwo.shapes 21133880208166).formula (4/7) (2) L) :
    ((12645620/10^8:ℚ):ℝ) < q :=
  (comparison soTwo.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

theorem soThree_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100] soThree.center soThree.shapes 20296189787894).jointStates (2) keys variance L q)
    (hf : (ledger (2) [100] soThree.center soThree.shapes 20296189787894).formula (3/5) (2) L) :
    ((16683950/10^8:ℚ):ℝ) < q :=
  (comparison soThree.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

theorem uspHalf_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100, 52, 26, 14, 10, 4] uspHalf.center uspHalf.shapes 35348485768498).jointStates (5/2) keys variance L q)
    (hf : (ledger (5/2) [100, 52, 26, 14, 10, 4] uspHalf.center uspHalf.shapes 35348485768498).formula (2/5) (5/2) L) :
    ((2515350/10^8:ℚ):ℝ) < q :=
  (comparison uspHalf.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

theorem uspTwo_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100] uspTwo.center uspTwo.shapes 21086148604883).jointStates (5/2) keys variance L q)
    (hf : (ledger (5/2) [100] uspTwo.center uspTwo.shapes 21086148604883).formula (4/9) (5/2) L) :
    ((12641380/10^8:ℚ):ℝ) < q :=
  (comparison uspTwo.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

theorem uspThree_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100] uspThree.center uspThree.shapes 20283567659298).jointStates (5/2) keys variance L q)
    (hf : (ledger (5/2) [100] uspThree.center uspThree.shapes 20283567659298).formula (6/13) (5/2) L) :
    ((16683200/10^8:ℚ):ℝ) < q :=
  (comparison uspThree.certified (by norm_num) L q (of_joint _ _ _ _ _ L q hs) hf).2

end PoissonMaster.MultiPacket.Events
