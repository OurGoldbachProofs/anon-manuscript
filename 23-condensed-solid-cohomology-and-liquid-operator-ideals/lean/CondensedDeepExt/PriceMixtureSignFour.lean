import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def signFour (i j : ℕ) : ℤ :=
  if ((11096401195463836894 : ℕ) >>> (8*i+j)) % 2 = 1 then 1 else -1

def signFourLeft (k i : ℕ) : ℤ :=
  if k = 1 ∧ i = 3 then 1 else
  if i = k then 1 else 0

def signFourRight (k j : ℕ) : ℤ :=
  if k = 3 then signFour k j - signFour 1 j else
  signFour k j

def signFourCap (k : ℕ) : ℕ :=
  if k = 0 then 235471 else
  if k = 1 then 247147 else
  if k = 2 then 194377 else
  if k = 3 then 92832 else
  if k = 4 then 148338 else
  if k = 5 then 122450 else
  if k = 6 then 93447 else
  if k = 7 then 58868 else
  0

theorem signFour_bound : Certificate 8 signFour :=
  sound (Y := signFourLeft) (X := signFourRight) (u := signFourCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
