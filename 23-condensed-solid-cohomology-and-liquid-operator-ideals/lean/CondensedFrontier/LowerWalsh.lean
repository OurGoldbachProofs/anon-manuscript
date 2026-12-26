import CondensedFrontier.LowerPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
namespace CondensedFrontier.LowerPowers

def left2 (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 3 then 1 else
  if i = 1 ∧ j = 1 then 1 else
  if i = 1 ∧ j = 2 then -1 else
  if i = 2 ∧ j = 1 then 1 else
  if i = 2 ∧ j = 2 then 1 else
  if i = 2 ∧ j = 3 then 1 else
  if i = 3 ∧ j = 0 then 1 else
  0

def right2 (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 1 then -1 else
  if i = 0 ∧ j = 2 then -1 else
  if i = 0 ∧ j = 3 then 2 else
  if i = 1 ∧ j = 1 then -1 else
  if i = 1 ∧ j = 2 then 1 else
  if i = 2 ∧ j = 0 then 1 else
  if i = 2 ∧ j = 3 then -1 else
  if i = 3 ∧ j = 0 then 1 else
  if i = 3 ∧ j = 1 then 1 else
  if i = 3 ∧ j = 2 then 1 else
  if i = 3 ∧ j = 3 then 1 else
  0

def roots2 (i : ℕ) : ℕ :=
  if i = 0 then 58356363 else
  if i = 1 then 88003499 else
  if i = 2 then 105242045 else
  if i = 3 then 125907018 else
  0

theorem tensor2 {t : ℝ} (hl : 64248049/100000000 ≤ t)
    (hu : t ≤ 64248050/100000000) : witness t (1015734/1000000) 4 2 := by
  apply certify (Y := left2) (X := right2) (u := roots2) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) _ hl hu
  norm_num [CondensedDeepExt.Mixture.total,roots2]

def left3 (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 0 then 1 else
  if i = 0 ∧ j = 2 then 1 else
  if i = 0 ∧ j = 3 then 1 else
  if i = 0 ∧ j = 4 then 1 else
  if i = 0 ∧ j = 5 then 1 else
  if i = 0 ∧ j = 6 then 1 else
  if i = 0 ∧ j = 7 then 1 else
  if i = 1 ∧ j = 1 then 1 else
  if i = 2 ∧ j = 2 then 1 else
  if i = 2 ∧ j = 4 then 1 else
  if i = 2 ∧ j = 6 then -2 else
  if i = 2 ∧ j = 7 then -3 else
  if i = 3 ∧ j = 3 then 1 else
  if i = 3 ∧ j = 5 then -1 else
  if i = 4 ∧ j = 2 then 1 else
  if i = 4 ∧ j = 4 then -1 else
  if i = 5 ∧ j = 3 then 1 else
  if i = 5 ∧ j = 5 then 1 else
  if i = 5 ∧ j = 7 then 1 else
  if i = 6 ∧ j = 0 then 1 else
  if i = 6 ∧ j = 6 then -1 else
  if i = 6 ∧ j = 7 then -1 else
  if i = 7 ∧ j = 7 then 2 else
  0

def right3 (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 0 then 1 else
  if i = 0 ∧ j = 1 then 1 else
  if i = 1 ∧ j = 0 then 1 else
  if i = 1 ∧ j = 1 then -1 else
  if i = 1 ∧ j = 2 then 1 else
  if i = 1 ∧ j = 3 then -1 else
  if i = 1 ∧ j = 4 then 1 else
  if i = 1 ∧ j = 5 then -1 else
  if i = 1 ∧ j = 6 then 1 else
  if i = 1 ∧ j = 7 then -1 else
  if i = 2 ∧ j = 6 then -1 else
  if i = 2 ∧ j = 7 then -1 else
  if i = 3 ∧ j = 2 then -1 else
  if i = 3 ∧ j = 3 then 1 else
  if i = 3 ∧ j = 4 then 1 else
  if i = 3 ∧ j = 5 then -1 else
  if i = 4 ∧ j = 2 then -1 else
  if i = 4 ∧ j = 3 then -1 else
  if i = 4 ∧ j = 4 then 1 else
  if i = 4 ∧ j = 5 then 1 else
  if i = 5 ∧ j = 1 then -2 else
  if i = 5 ∧ j = 6 then -1 else
  if i = 5 ∧ j = 7 then 1 else
  if i = 6 ∧ j = 2 then 1 else
  if i = 6 ∧ j = 3 then 1 else
  if i = 6 ∧ j = 4 then 1 else
  if i = 6 ∧ j = 5 then 1 else
  if i = 6 ∧ j = 6 then 1 else
  if i = 6 ∧ j = 7 then 1 else
  if i = 7 ∧ j = 3 then 1 else
  if i = 7 ∧ j = 5 then 1 else
  if i = 7 ∧ j = 7 then -2 else
  0

def roots3 (i : ℕ) : ℕ :=
  if i = 0 then 150379038 else
  if i = 1 then 105191717 else
  if i = 2 then 69212594 else
  if i = 3 then 73524410 else
  if i = 4 then 98747227 else
  if i = 5 then 75964415 else
  if i = 6 then 120409942 else
  if i = 7 then 40761000 else
  0

theorem tensor3 {t : ℝ} (hl : 64248049/100000000 ≤ t)
    (hu : t ≤ 64248050/100000000) : witness t (1026653/1000000) 8 3 := by
  apply certify (Y := left3) (X := right3) (u := roots3) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) _ hl hu
  norm_num [CondensedDeepExt.Mixture.total,roots3]

end CondensedFrontier.LowerPowers
