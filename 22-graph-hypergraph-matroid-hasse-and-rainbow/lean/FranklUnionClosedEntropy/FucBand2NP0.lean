/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand2Tests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band2

lemma hn_L0 : checkRange (checkNRow) 1 0 = true := by decide
lemma hn_L1 : checkRange (checkNRow) 1 2 = true := by decide
lemma hn_L2 : checkRange (checkNRow) 1 4 = true := by decide
lemma hn_L3 : checkRange (checkNRow) 1 6 = true := by decide
lemma hn_L4 : checkRange (checkNRow) 1 8 = true := by decide
lemma hn_L5 : checkRange (checkNRow) 1 10 = true := by decide
lemma hn_L6 : checkRange (checkNRow) 1 12 = true := by decide
lemma hn_L7 : checkRange (checkNRow) 1 14 = true := by decide
lemma hn_L8 : checkRange (checkNRow) 1 16 = true := by decide
lemma hn_L9 : checkRange (checkNRow) 1 18 = true := by decide
lemma hn_L10 : checkRange (checkNRow) 1 20 = true := by decide
lemma hn_L11 : checkRange (checkNRow) 1 22 = true := by decide

end FranklUnionClosedEntropy.Band2
