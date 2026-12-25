import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def paley (i j : ℕ) : ℤ :=
  let r := (i+11-j)%11
  if i = 0 ∨ j = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 then 1 else -1

def paleyLeft (k i : ℕ) : ℤ :=
  if k = 0 ∧ i = 6 then 1 else
  if k = 1 ∧ i = 8 then 1 else
  if k = 3 ∧ i = 11 then 1 else
  if k = 4 ∧ i = 10 then 1 else
  if k = 2 ∧ i = 5 then 1 else
  if i = k then 1 else 0

def paleyRight (k j : ℕ) : ℤ :=
  if k = 6 then paley k j - paley 0 j else
  if k = 8 then paley k j - paley 1 j else
  if k = 11 then paley k j - paley 3 j else
  if k = 10 then paley k j - paley 4 j else
  if k = 5 then paley k j - paley 2 j else
  paley k j

def paleyCap (k : ℕ) : ℕ :=
  if k = 0 then 489098 else
  if k = 1 then 446559 else
  if k = 2 then 459234 else
  if k = 3 then 376336 else
  if k = 4 then 353569 else
  if k = 5 then 247659 else
  if k = 6 then 215501 else
  if k = 7 then 253290 else
  if k = 8 then 166021 else
  if k = 9 then 180185 else
  if k = 10 then 110576 else
  if k = 11 then 64793 else
  0

theorem paley_bound : Certificate 12 paley :=
  sound (Y := paleyLeft) (X := paleyRight) (u := paleyCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
