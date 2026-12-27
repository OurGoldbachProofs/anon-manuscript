/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand5Tests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band5

lemma hn_L0 : checkRange (checkNRow) 0 0 = true := by decide
lemma hn_L1 : checkRange (checkNRow) 0 1 = true := by decide
lemma hn_L2 : checkRange (checkNRow) 0 2 = true := by decide
lemma hn_L3 : checkRange (checkNRow) 0 3 = true := by decide
lemma hn_L4 : checkRange (checkNRow) 0 4 = true := by decide
lemma hn_L5 : checkRange (checkNRow) 0 5 = true := by decide
lemma hn_L6 : checkRange (checkNRow) 0 6 = true := by decide
lemma hn_L7 : checkRange (checkNRow) 0 7 = true := by decide
lemma hn_L8 : checkRange (checkNRow) 0 8 = true := by decide
lemma hn_L9 : checkRange (checkNRow) 0 9 = true := by decide
lemma hn_L10 : checkRange (checkNRow) 0 10 = true := by decide
lemma hn_L11 : checkRange (checkNRow) 0 11 = true := by decide

end FranklUnionClosedEntropy.Band5
