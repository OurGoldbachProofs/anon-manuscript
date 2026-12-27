/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand3Tests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band3

lemma hn_L12 : checkRange (checkNRow) 1 24 = true := by decide
lemma hn_L13 : checkRange (checkNRow) 1 26 = true := by decide
lemma hn_L14 : checkRange (checkNRow) 1 28 = true := by decide
lemma hn_L15 : checkRange (checkNRow) 1 30 = true := by decide

end FranklUnionClosedEntropy.Band3
