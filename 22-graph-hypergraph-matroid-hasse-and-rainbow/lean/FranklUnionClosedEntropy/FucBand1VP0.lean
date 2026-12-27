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

lemma hv_L0 : checkRange (checkVRow) 2 0 = true := by decide
lemma hv_L1 : checkRange (checkVRow) 2 4 = true := by decide
lemma hv_L2 : checkRange (checkVRow) 2 8 = true := by decide
lemma hv_L3 : checkRange (checkVRow) 2 12 = true := by decide
lemma hv_L4 : checkRange (checkVRow) 2 16 = true := by decide
lemma hv_L5 : checkRange (checkVRow) 2 20 = true := by decide
lemma hv_L6 : checkRange (checkVRow) 2 24 = true := by decide
lemma hv_L7 : checkRange (checkVRow) 2 28 = true := by decide
lemma hv_L8 : checkRange (checkVRow) 2 32 = true := by decide
lemma hv_L9 : checkRange (checkVRow) 2 36 = true := by decide
lemma hv_L10 : checkRange (checkVRow) 2 40 = true := by decide
lemma hv_L11 : checkRange (checkVRow) 2 44 = true := by decide

end FranklUnionClosedEntropy.Band1
