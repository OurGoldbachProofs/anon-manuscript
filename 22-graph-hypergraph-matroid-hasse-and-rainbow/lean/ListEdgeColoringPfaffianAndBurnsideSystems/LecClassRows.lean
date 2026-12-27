import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ} (σ : FixedZero p) (d t : F p) (f : Starter p)

theorem exchange_l (x : F p) :
    exchange p (.inl x) = if x = 0 then .inr 0 else .inl x := by
  by_cases hx : x = 0
  · simp [exchange, hx]
  rw [ite_eq_right hx, exchange, Equiv.swap_apply_of_ne_of_ne (by simpa) (by simp)]

theorem exchange_r (x : F p) :
    exchange p (.inr x) = if x = 0 then .inl 0 else .inr x := by
  by_cases hx : x = 0
  · simp [exchange, hx]
  rw [ite_eq_right hx, exchange, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]

def inside (t : F p) (f : Starter p) (x y : F p) : V p :=
  if y = x then .inr 0 else .inl (x + t + f.val (y - x))

def cross (σ : FixedZero p) (d t x y : F p) : V p :=
  if y - x - d = 0 then .inl (x + t) else .inr (σ.val (y - x - d))

theorem starter_zero (x : F p) : f.val x = 0 ↔ x = 0 :=
  ⟨fun h => f.val.injective (h.trans f.property.1.symm), fun h => h ▸ f.property.1⟩

theorem fixed_zero (x : F p) : σ.val x = 0 ↔ x = 0 :=
  ⟨fun h => σ.val.injective (h.trans σ.property.symm), fun h => h ▸ σ.property⟩

theorem left_l (x y : F p) :
    leftRow σ d t f x (.inl y) = inside t f x y := by
  simp only [leftRow, Equiv.trans_apply, shift_l, mix_l, exchange_l, starter_zero,
    inside, show -x + y = y - x by abel, sub_eq_zero]
  split <;> simp

theorem left_r (x y : F p) :
    leftRow σ d t f x (.inr y) = cross σ d t x y := by
  simp only [leftRow, Equiv.trans_apply, shift_r, mix_r, exchange_r, fixed_zero,
    cross, show -(x + d) + y = y - x - d by abel]
  split <;> simp

theorem right_r (x y : F p) :
    rightRow σ d t f x (.inr y) = inside (-d + t) f x y := by
  simp only [rightRow, Equiv.trans_apply, shift_r, reverse_r, mix_l, exchange_l, starter_zero,
    inside, show -x + y = y - x by abel, sub_eq_zero]
  split <;> simp [sub_eq_add_neg, add_assoc]

theorem right_l (x y : F p) :
    rightRow σ d t f x (.inl y) = cross σ d t y x := by
  simp only [rightRow, Equiv.trans_apply, shift_l, reverse_l, mix_r, exchange_r, fixed_zero,
    cross, show -(-(x - d) + y) = x - y - d by abel]
  split
  · rename_i h
    have hx : x - d = y := sub_eq_zero.mp (by rw [show x - d - y = x - y - d by abel, h])
    simp [hx]
  simp

end Lec.Layers
