import CondensedDeepExt.PriceMixture

namespace CondensedDeepExt.Mixture

set_option maxRecDepth 8192

def walshSixteenLeft (k i : ℕ) : ℤ :=
  if k = 0 ∧ i = 8 then 1 else
  if k = 1 ∧ i = 9 then 1 else
  if k = 2 ∧ i = 10 then 1 else
  if i = k then 1 else 0

def walshSixteenRight (k j : ℕ) : ℤ :=
  if k = 8 then walsh k j - walsh 0 j else
  if k = 9 then walsh k j - walsh 1 j else
  if k = 10 then walsh k j - walsh 2 j else
  walsh k j

def walshSixteenCap (k : ℕ) : ℕ :=
  if k = 0 then 782277 else
  if k = 1 then 742838 else
  if k = 2 then 702760 else
  if k = 3 then 632324 else
  if k = 4 then 599467 else
  if k = 5 then 565682 else
  if k = 6 then 530857 else
  if k = 7 then 494849 else
  if k = 8 then 296675 else
  if k = 9 then 271406 else
  if k = 10 then 244900 else
  if k = 11 then 334419 else
  if k = 12 then 288194 else
  if k = 13 then 237899 else
  if k = 14 then 181551 else
  if k = 15 then 114370 else
  0

theorem walshSixteen_bound : Certificate 16 walsh :=
  sound (Y := walshSixteenLeft) (X := walshSixteenRight) (u := walshSixteenCap)
    (by decide +kernel) (by decide +kernel)

end CondensedDeepExt.Mixture
