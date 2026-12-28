import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveRows
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def p : ℤ := 342435
def q : ℤ := 1000000

theorem q_pos : 0 < q := by decide

def supply4 (d g i j : Mark) : ℤ :=
  (if d ≠ .back ∧ g ≠ .back ∧ i ≠ .back ∧ j ≠ .back then q else 0) - p -
    (if d = .arrow ∧ g = .arrow ∧ i = .arrow ∧ j = .arrow then q - p else 0)

def degPart (a b c d e f h : Mark) : ℤ :=
  (w a b c e f h : ℤ) * ((if d = .arrow then q else 0) - p)

def threePart (a b c d e f g h i : Mark) : ℤ :=
  if a = .back ∧ b = .back then (i3 c e f h : ℤ) * supply4 d g i i else 0

def fourPart (a b c d e f g h i j : Mark) : ℤ :=
  if a = .back ∧ b = .back ∧ c = .back then (i4 e f h : ℤ) * supply4 d g i j else 0

def dot (c f h d g i : Mark) : List Row → ℤ
  | [] => 0
  | v :: tail => v c f h * v d g i + dot c f h d g i tail

def score (a b c d e f g h i j : Mark) : ℤ :=
  degPart a b c d e f h + threePart a b c d e f g h i +
  fourPart a b c d e f g h i j + q * dot c f h d g i (rows a b e)

end Chc.Five
