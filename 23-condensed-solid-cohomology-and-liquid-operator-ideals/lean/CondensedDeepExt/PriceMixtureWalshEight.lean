import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def walshEightLeft (k i : ℕ) : ℤ :=
  if k = 0 ∧ i = 4 then 1 else
  if k = 1 ∧ i = 5 then 1 else
  if i = k then 1 else 0

def walshEightRight (k j : ℕ) : ℤ :=
  if k = 4 then walsh k j - walsh 0 j else
  if k = 5 then walsh k j - walsh 1 j else
  walsh k j

def walshEightCap (k : ℕ) : ℕ :=
  if k = 0 then 253654 else
  if k = 1 then 227870 else
  if k = 2 then 194377 else
  if k = 3 then 172131 else
  if k = 4 then 98649 else
  if k = 5 then 81433 else
  if k = 6 then 93447 else
  if k = 7 then 58868 else
  0

theorem walshEight_bound : Certificate 8 walsh :=
  sound (Y := walshEightLeft) (X := walshEightRight) (u := walshEightCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
