/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand0Tests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band0

lemma hn_L24 : checkRange (checkNRow) 1 48 = true := by decide
lemma hn_L25 : checkRange (checkNRow) 1 50 = true := by decide
lemma hn_L26 : checkRange (checkNRow) 1 52 = true := by decide
lemma hn_L27 : checkRange (checkNRow) 1 54 = true := by decide
lemma hn_L28 : checkRange (checkNRow) 1 56 = true := by decide
lemma hn_L29 : checkRange (checkNRow) 1 58 = true := by decide
lemma hn_L30 : checkRange (checkNRow) 1 60 = true := by decide
lemma hn_L31 : checkRange (checkNRow) 1 62 = true := by decide

end FranklUnionClosedEntropy.Band0
