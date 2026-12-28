import BostonMarkinMinimalRamificationLifting.BmrWordOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R]

theorem deep_product {m n : ℕ} {a b : Words R ι} (ha : deep m a) (hb : deep n b) :
    deep (m+n) (a*b) := by
  intro w
  induction w generalizing m a with
  | nil =>
    intro h
    change a [] * b [] = 0
    by_cases hm : m = 0
    · rw [hb [] (by omega), mul_zero]
    · rw [ha [] (by simp; omega), zero_mul]
  | cons i w ih =>
    intro h
    change a [] * b (i::w) + (fox i a * b) w = 0
    simp only [List.length_cons] at h
    cases m with
    | zero =>
      rw [hb _ (by simp; omega), mul_zero, zero_add, ih (depth_zero _) (by omega)]
    | succ m =>
      rw [ha [] (by simp), zero_mul, zero_add, ih (fox_depth i ha) (by omega)]

theorem deep_power {m : ℕ} {a : Words R ι} (ha : deep m a) (k : ℕ) :
    deep (k*m) (a^k) := by
  induction k with
  | zero => rw [zero_mul]; exact depth_zero _
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact deep_product ih ha

theorem sandwich {n : ℕ} {a : Words R ι} (h : deep n a) (u v : Words R ι) :
    deep n (u*a*v) := by
  simpa only [zero_add,add_zero] using deep_product (deep_product (depth_zero u) h) (depth_zero v)

end BostonMarkinMinimalRamificationLifting

end
