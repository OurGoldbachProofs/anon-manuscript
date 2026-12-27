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

lemma hn_L12 : checkRange (checkNRow) 0 12 = true := by decide
lemma hn_L13 : checkRange (checkNRow) 0 13 = true := by decide
lemma hn_L14 : checkRange (checkNRow) 0 14 = true := by decide
lemma hn_L15 : checkRange (checkNRow) 0 15 = true := by decide
lemma hn_L16 : checkRange (checkNRow) 0 16 = true := by decide
lemma hn_L17 : checkRange (checkNRow) 0 17 = true := by decide
lemma hn_L18 : checkRange (checkNRow) 0 18 = true := by decide
lemma hn_L19 : checkRange (checkNRow) 0 19 = true := by decide
lemma hn_L20 : checkRange (checkNRow) 0 20 = true := by decide
lemma hn_L21 : checkRange (checkNRow) 0 21 = true := by decide
lemma hn_L22 : checkRange (checkNRow) 0 22 = true := by decide
lemma hn_L23 : checkRange (checkNRow) 0 23 = true := by decide

end FranklUnionClosedEntropy.Band5
