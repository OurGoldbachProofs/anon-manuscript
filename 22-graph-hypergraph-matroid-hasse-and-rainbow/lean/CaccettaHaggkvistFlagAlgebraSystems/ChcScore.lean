import CaccettaHaggkvistFlagAlgebraSystems.ChcCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

def degreeTerm (a b c d : Mark) : ℤ :=
  den * (excessWeight a b d : ℤ) * ((if c = .arrow then den else 0) - num)

def supply (c e f : Mark) : ℤ :=
  (if c ≠ .back ∧ e ≠ .back ∧ f ≠ .back then den else 0) - num -
    (if c = .arrow ∧ e = .arrow ∧ f = .arrow then den - num else 0)

def indTerm (a b c d e f : Mark) : ℤ :=
  if a = .back ∧ b = .back then den * (indWeight d : ℤ) * supply c e f else 0

def reserve (c e : Mark) : ℤ :=
  (if c ≠ .back ∧ e ≠ .back then den else 0) -
    (if c = .arrow ∧ e = .arrow then den else 0) - num

def fork (b c d e f : Mark) : ℤ :=
  if (b = .arrow ∧ d = .arrow) ∧ (c = .arrow ∧ e = .arrow) ∧ f = .blank
  then 1 else 0

def gapTerm (a b c d e f : Mark) : ℤ :=
  if a = .arrow then (pairWeight : ℤ) *
    (den * den * fork b c d e f + 2 * tanNum * reserve c e + tanNum * tanNum)
  else 0

def gram (a b c d e : Mark) : ℤ :=
  den * den * (if a = .blank then vec0 b d * vec0 c e else
    if a = .arrow then vec1 b d * vec1 c e + vec2 b d * vec2 c e else 0)

def score (a b c d e f : Mark) : ℤ :=
  degreeTerm a b c d + indTerm a b c d e f + gapTerm a b c d e f + gram a b c d e

end Chc
