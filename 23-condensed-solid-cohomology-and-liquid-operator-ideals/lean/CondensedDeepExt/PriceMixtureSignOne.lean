import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def signOne (i j : ℕ) : ℤ :=
  if ((15240903764099523461 : ℕ) >>> (8*i+j)) % 2 = 1 then 1 else -1

def signOneLeft (k i : ℕ) : ℤ :=
  if k = 1 ∧ i = 3 then 1 else
  if i = k then 1 else 0

def signOneRight (k j : ℕ) : ℤ :=
  if k = 3 then signOne k j - signOne 1 j else
  signOne k j

def signOneCap (k : ℕ) : ℕ :=
  if k = 0 then 235471 else
  if k = 1 then 247147 else
  if k = 2 then 194377 else
  if k = 3 then 79371 else
  if k = 4 then 148338 else
  if k = 5 then 122450 else
  if k = 6 then 93447 else
  if k = 7 then 58868 else
  0

theorem signOne_bound : Certificate 8 signOne :=
  sound (Y := signOneLeft) (X := signOneRight) (u := signOneCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
