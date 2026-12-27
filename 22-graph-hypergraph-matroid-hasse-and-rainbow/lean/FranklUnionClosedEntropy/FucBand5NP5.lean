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

lemma hn_L60 : checkRange (checkNRow) 0 60 = true := by decide
lemma hn_L61 : checkRange (checkNRow) 0 61 = true := by decide
lemma hn_L62 : checkRange (checkNRow) 0 62 = true := by decide
lemma hn_L63 : checkRange (checkNRow) 0 63 = true := by decide
lemma hn_L64 : checkRange (checkNRow) 0 64 = true := by decide
lemma hn_L65 : checkRange (checkNRow) 0 65 = true := by decide
lemma hn_L66 : checkRange (checkNRow) 0 66 = true := by decide
lemma hn_L67 : checkRange (checkNRow) 0 67 = true := by decide
lemma hn_L68 : checkRange (checkNRow) 0 68 = true := by decide
lemma hn_L69 : checkRange (checkNRow) 0 69 = true := by decide
lemma hn_L70 : checkRange (checkNRow) 0 70 = true := by decide
lemma hn_L71 : checkRange (checkNRow) 0 71 = true := by decide

end FranklUnionClosedEntropy.Band5
