/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand1Tests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band1

lemma hv_L12 : checkRange (checkVRow) 2 48 = true := by decide
lemma hv_L13 : checkRange (checkVRow) 2 52 = true := by decide
lemma hv_L14 : checkRange (checkVRow) 2 56 = true := by decide
lemma hv_L15 : checkRange (checkVRow) 2 60 = true := by decide

end FranklUnionClosedEntropy.Band1
