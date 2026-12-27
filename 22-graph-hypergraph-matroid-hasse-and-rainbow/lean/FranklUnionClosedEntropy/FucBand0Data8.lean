/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBandVerify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band0

def witRow_112 (i : ℕ) : Option Vec6 :=
  match i / 8, i % 8 with
  |  0, 0 => none |  0, 1 => none |  0, 2 => some (88311, 1, 1, 5541, 5541, 605) |  0, 3 => none
  |  0, 4 => none |  0, 5 => none |  0, 6 => none |  0, 7 => none
  |  1, 0 => none |  1, 1 => none |  1, 2 => none |  1, 3 => none
  |  1, 4 => none |  1, 5 => none |  1, 6 => none |  1, 7 => none
  |  2, 0 => none |  2, 1 => some (94578, 1, 1, 2662, 2662, 95) |  2, 2 => some (95652, 1, 1, 2143, 2143, 59) |  2, 3 => none
  |  2, 4 => none |  2, 5 => none |  2, 6 => none |  2, 7 => none
  |  3, 0 => none |  3, 1 => none |  3, 2 => none |  3, 3 => none
  |  3, 4 => none |  3, 5 => some (89859, 1, 1, 3514, 6279, 346) |  3, 6 => none |  3, 7 => none
  |  4, 0 => none |  4, 1 => some (91642, 1, 1, 4037, 4037, 282) |  4, 2 => none |  4, 3 => none
  |  4, 4 => none |  4, 5 => some (97554, 1, 1, 1216, 1216, 12) |  4, 6 => none |  4, 7 => none
  |  5, 0 => none |  5, 1 => none |  5, 2 => none |  5, 3 => none
  |  5, 4 => none |  5, 5 => none |  5, 6 => none |  5, 7 => none
  |  6, 0 => none |  6, 1 => none |  6, 2 => none |  6, 3 => none
  |  6, 4 => none |  6, 5 => none |  6, 6 => none |  6, 7 => none
  |  7, 0 => none |  7, 1 => none |  7, 2 => none |  7, 3 => none
  |  7, 4 => none |  7, 5 => none |  7, 6 => none |  7, 7 => none
  |  8, 0 => none |  8, 1 => none |  8, 2 => some (92687, 1, 1, 3033, 4096, 181) |  8, 3 => none
  |  8, 4 => none |  8, 5 => none |  8, 6 => none |  8, 7 => none
  |  9, 0 => none |  9, 1 => none |  9, 2 => some (978601, 1, 1, 1730, 19639, 27) |  9, 3 => none
  |  9, 4 => some (96854, 1, 1, 1559, 1559, 26) |  9, 5 => none |  9, 6 => some (89223, 1, 1, 5155, 5155, 464) |  9, 7 => some (92385, 1, 1, 3701, 3701, 211)
  | 10, 0 => none | 10, 1 => none | 10, 2 => none | 10, 3 => none
  | 10, 4 => none | 10, 5 => none | 10, 6 => none | 10, 7 => none
  | 11, 0 => none | 11, 1 => none | 11, 2 => none | 11, 3 => some (89603, 1, 1, 4279, 5713, 403)
  | 11, 4 => none | 11, 5 => none | 11, 6 => some (93985, 1, 1, 2942, 2942, 130) | 11, 7 => none
  | 12, 0 => none | 12, 1 => some (88711, 1, 1, 4623, 6136, 528) | 12, 2 => none | 12, 3 => none
  | 12, 4 => none | 12, 5 => some (97362, 1, 1, 1087, 1534, 15) | 12, 6 => some (96452, 1, 1, 1754, 1754, 37) | 12, 7 => none
  | 13, 0 => none | 13, 1 => none | 13, 2 => none | 13, 3 => none
  | 13, 4 => none | 13, 5 => none | 13, 6 => none | 13, 7 => none
  | 14, 0 => none
  | _, _ => none

end FranklUnionClosedEntropy.Band0
