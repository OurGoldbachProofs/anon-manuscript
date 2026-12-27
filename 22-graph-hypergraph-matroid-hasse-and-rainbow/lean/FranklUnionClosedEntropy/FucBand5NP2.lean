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

lemma hn_L24 : checkRange (checkNRow) 0 24 = true := by decide
lemma hn_L25 : checkRange (checkNRow) 0 25 = true := by decide
lemma hn_L26 : checkRange (checkNRow) 0 26 = true := by decide
lemma hn_L27 : checkRange (checkNRow) 0 27 = true := by decide
lemma hn_L28 : checkRange (checkNRow) 0 28 = true := by decide
lemma hn_L29 : checkRange (checkNRow) 0 29 = true := by decide
lemma hn_L30 : checkRange (checkNRow) 0 30 = true := by decide
lemma hn_L31 : checkRange (checkNRow) 0 31 = true := by decide
lemma hn_L32 : checkRange (checkNRow) 0 32 = true := by decide
lemma hn_L33 : checkRange (checkNRow) 0 33 = true := by decide
lemma hn_L34 : checkRange (checkNRow) 0 34 = true := by decide
lemma hn_L35 : checkRange (checkNRow) 0 35 = true := by decide

end FranklUnionClosedEntropy.Band5
