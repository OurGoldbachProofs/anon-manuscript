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

lemma hn_L84 : checkRange (checkNRow) 0 84 = true := by decide
lemma hn_L85 : checkRange (checkNRow) 0 85 = true := by decide
lemma hn_L86 : checkRange (checkNRow) 0 86 = true := by decide
lemma hn_L87 : checkRange (checkNRow) 0 87 = true := by decide
lemma hn_L88 : checkRange (checkNRow) 0 88 = true := by decide
lemma hn_L89 : checkRange (checkNRow) 0 89 = true := by decide
lemma hn_L90 : checkRange (checkNRow) 0 90 = true := by decide
lemma hn_L91 : checkRange (checkNRow) 0 91 = true := by decide
lemma hn_L92 : checkRange (checkNRow) 0 92 = true := by decide
lemma hn_L93 : checkRange (checkNRow) 0 93 = true := by decide
lemma hn_L94 : checkRange (checkNRow) 0 94 = true := by decide
lemma hn_L95 : checkRange (checkNRow) 0 95 = true := by decide

end FranklUnionClosedEntropy.Band5
