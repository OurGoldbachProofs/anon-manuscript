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

lemma hn_L120 : checkRange (checkNRow) 0 120 = true := by decide
lemma hn_L121 : checkRange (checkNRow) 0 121 = true := by decide
lemma hn_L122 : checkRange (checkNRow) 0 122 = true := by decide
lemma hn_L123 : checkRange (checkNRow) 0 123 = true := by decide
lemma hn_L124 : checkRange (checkNRow) 0 124 = true := by decide
lemma hn_L125 : checkRange (checkNRow) 0 125 = true := by decide
lemma hn_L126 : checkRange (checkNRow) 0 126 = true := by decide
lemma hn_L127 : checkRange (checkNRow) 0 127 = true := by decide

end FranklUnionClosedEntropy.Band5
