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

lemma hn_L12 : checkRange (checkNRow) 1 24 = true := by decide
lemma hn_L13 : checkRange (checkNRow) 1 26 = true := by decide
lemma hn_L14 : checkRange (checkNRow) 1 28 = true := by decide
lemma hn_L15 : checkRange (checkNRow) 1 30 = true := by decide
lemma hn_L16 : checkRange (checkNRow) 1 32 = true := by decide
lemma hn_L17 : checkRange (checkNRow) 1 34 = true := by decide
lemma hn_L18 : checkRange (checkNRow) 1 36 = true := by decide
lemma hn_L19 : checkRange (checkNRow) 1 38 = true := by decide
lemma hn_L20 : checkRange (checkNRow) 1 40 = true := by decide
lemma hn_L21 : checkRange (checkNRow) 1 42 = true := by decide
lemma hn_L22 : checkRange (checkNRow) 1 44 = true := by decide
lemma hn_L23 : checkRange (checkNRow) 1 46 = true := by decide

end FranklUnionClosedEntropy.Band1
