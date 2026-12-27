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

lemma hv_L24 : checkRange (checkVRow) 2 96 = true := by decide
lemma hv_L25 : checkRange (checkVRow) 2 100 = true := by decide
lemma hv_L26 : checkRange (checkVRow) 2 104 = true := by decide
lemma hv_L27 : checkRange (checkVRow) 2 108 = true := by decide
lemma hv_L28 : checkRange (checkVRow) 2 112 = true := by decide
lemma hv_L29 : checkRange (checkVRow) 2 116 = true := by decide
lemma hv_L30 : checkRange (checkVRow) 2 120 = true := by decide
lemma hv_L31 : checkRange (checkVRow) 2 124 = true := by decide

end FranklUnionClosedEntropy.Band0
