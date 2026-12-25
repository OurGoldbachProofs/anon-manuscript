import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def signZero (i j : ℕ) : ℤ :=
  if ((8011400761231426744 : ℕ) >>> (8*i+j)) % 2 = 1 then 1 else -1

def signZeroLeft (k i : ℕ) : ℤ :=
  if k = 3 ∧ i = 6 then 1 else
  if k = 1 ∧ i = 4 then -1 else
  if i = k then 1 else 0

def signZeroRight (k j : ℕ) : ℤ :=
  if k = 6 then signZero k j - signZero 3 j else
  if k = 4 then signZero k j + signZero 1 j else
  signZero k j

def signZeroCap (k : ℕ) : ℕ :=
  if k = 0 then 235471 else
  if k = 1 then 236691 else
  if k = 2 then 194377 else
  if k = 3 then 180861 else
  if k = 4 then 92832 else
  if k = 5 then 122450 else
  if k = 6 then 48203 else
  if k = 7 then 58868 else
  0

theorem signZero_bound : Certificate 8 signZero :=
  sound (Y := signZeroLeft) (X := signZeroRight) (u := signZeroCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
