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

lemma hn_L96 : checkRange (checkNRow) 0 96 = true := by decide
lemma hn_L97 : checkRange (checkNRow) 0 97 = true := by decide
lemma hn_L98 : checkRange (checkNRow) 0 98 = true := by decide
lemma hn_L99 : checkRange (checkNRow) 0 99 = true := by decide
lemma hn_L100 : checkRange (checkNRow) 0 100 = true := by decide
lemma hn_L101 : checkRange (checkNRow) 0 101 = true := by decide
lemma hn_L102 : checkRange (checkNRow) 0 102 = true := by decide
lemma hn_L103 : checkRange (checkNRow) 0 103 = true := by decide
lemma hn_L104 : checkRange (checkNRow) 0 104 = true := by decide
lemma hn_L105 : checkRange (checkNRow) 0 105 = true := by decide
lemma hn_L106 : checkRange (checkNRow) 0 106 = true := by decide
lemma hn_L107 : checkRange (checkNRow) 0 107 = true := by decide

end FranklUnionClosedEntropy.Band5
