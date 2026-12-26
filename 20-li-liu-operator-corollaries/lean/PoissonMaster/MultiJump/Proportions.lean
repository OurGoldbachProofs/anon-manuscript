import PoissonMaster.MultiJump.StateResults
import PoissonMaster.MultiJump.Accounts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events
open EventMoments

theorem soHalf_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100, 62, 36, 26, 26, 13] soHalf.center soHalf.shapes 36782045167127 soHalf.code).jointStates (2) rawKeys [] L q)
    (hf : (ledger (2) [100, 62, 36, 26, 26, 13] soHalf.center soHalf.shapes 36782045167127 soHalf.code).formula (1/2) (2) L) :
    0 < accounts (1/2) (2) 2679672 [100, 62, 36, 26, 26, 13] soHalf.center soHalf.shapes 36782045167127 soHalf.code soHalf.rows ∧ ((2679672/10^8:ℚ):ℝ) < q :=
  (comparison soHalf.arithmetic soHalf.mass soHalf.certified (by norm_num) L q hs hf).2

theorem soTwo_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100, 150, 110] soTwo.center soTwo.shapes 21171228020031 soTwo.code).jointStates (2) rawKeys [] L q)
    (hf : (ledger (2) [100, 150, 110] soTwo.center soTwo.shapes 21171228020031 soTwo.code).formula (4/7) (2) L) :
    0 < accounts (4/7) (2) 12665229 [100, 150, 110] soTwo.center soTwo.shapes 21171228020031 soTwo.code soTwo.rows ∧ ((12665229/10^8:ℚ):ℝ) < q :=
  (comparison soTwo.arithmetic soTwo.mass soTwo.certified (by norm_num) L q hs hf).2

theorem soThree_bound (L : Law) (q : ℝ)
    (hs : (ledger (2) [100] soThree.center soThree.shapes 20360420444460 soThree.code).jointStates (2) rawKeys [] L q)
    (hf : (ledger (2) [100] soThree.center soThree.shapes 20360420444460 soThree.code).formula (3/5) (2) L) :
    0 < accounts (3/5) (2) 16695172 [100] soThree.center soThree.shapes 20360420444460 soThree.code soThree.rows ∧ ((16695172/10^8:ℚ):ℝ) < q :=
  (comparison soThree.arithmetic soThree.mass soThree.certified (by norm_num) L q hs hf).2

theorem uspHalf_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100, 52, 26, 14, 10, 4] uspHalf.center uspHalf.shapes 36053056889762 uspHalf.code).jointStates (5/2) rawKeys [] L q)
    (hf : (ledger (5/2) [100, 52, 26, 14, 10, 4] uspHalf.center uspHalf.shapes 36053056889762 uspHalf.code).formula (2/5) (5/2) L) :
    0 < accounts (2/5) (5/2) 2588928 [100, 52, 26, 14, 10, 4] uspHalf.center uspHalf.shapes 36053056889762 uspHalf.code uspHalf.rows ∧ ((2588928/10^8:ℚ):ℝ) < q :=
  (comparison uspHalf.arithmetic uspHalf.mass uspHalf.certified (by norm_num) L q hs hf).2

theorem uspTwo_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100] uspTwo.center uspTwo.shapes 21127734226164 uspTwo.code).jointStates (5/2) rawKeys [] L q)
    (hf : (ledger (5/2) [100] uspTwo.center uspTwo.shapes 21127734226164 uspTwo.code).formula (4/9) (5/2) L) :
    0 < accounts (4/9) (5/2) 12662173 [100] uspTwo.center uspTwo.shapes 21127734226164 uspTwo.code uspTwo.rows ∧ ((12662173/10^8:ℚ):ℝ) < q :=
  (comparison uspTwo.arithmetic uspTwo.mass uspTwo.certified (by norm_num) L q hs hf).2

theorem uspThree_bound (L : Law) (q : ℝ)
    (hs : (ledger (5/2) [100] uspThree.center uspThree.shapes 20354228165324 uspThree.code).jointStates (5/2) rawKeys [] L q)
    (hf : (ledger (5/2) [100] uspThree.center uspThree.shapes 20354228165324 uspThree.code).formula (6/13) (5/2) L) :
    0 < accounts (6/13) (5/2) 16694780 [100] uspThree.center uspThree.shapes 20354228165324 uspThree.code uspThree.rows ∧ ((16694780/10^8:ℚ):ℝ) < q :=
  (comparison uspThree.arithmetic uspThree.mass uspThree.certified (by norm_num) L q hs hf).2

end PoissonMaster.MultiJump.Events
