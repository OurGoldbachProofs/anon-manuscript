import TutteFlowBoundaryPotentialSystems.TfbShoreDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block


structure Tariff (K : ℕ) where
  trees : ℕ
  unit : ℤ
  loss : ℤ
  tax : ℕ → ℕ → ℤ
  budget : unit * trees = 58140
  scale : 14535 ≤ unit
  positive : 0 ≤ loss
  taxPos : ∀ a b, 0 ≤ tax a b
  outside : 58140 / ((K - 3 : ℕ) : ℚ) ≤ loss
  spoke : 4 * (58140 / ((K - 2 : ℕ) : ℚ)) ≤ unit
  edge : ∀ a b, 5 ≤ a → 5 ≤ b → K + 2 ≤ a+b →
    (58140 : ℚ) / (min K a : ℕ) + 58140 / (min K b : ℕ) ≤ unit + (tax a b : ℚ)

theorem bill_pos (a b : ℕ) : 0 ≤ bill a b := by
  unfold bill toll
  split_ifs <;> omega

theorem bill_zero (a b : ℕ) (h : 25 ≤ a + b) : bill a b = 0 := by
  unfold bill toll
  split_ifs <;> omega

theorem price_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    (58140 : ℚ) / b ≤ 58140 / a :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h)

theorem taxed_ordered (K a b : ℕ) (hk : 20 ≤ K) (ha : 5 ≤ a) (ord : a ≤ b)
    (h : K + 2 ≤ a+b) :
    (58140 : ℚ) / (min K a : ℕ) + 58140 / (min K b : ℕ) ≤ 14535 + (bill a b : ℚ) := by
  have up : (0 : ℚ) ≤ bill a b := by exact_mod_cast bill_pos a b
  by_cases far : 20 ≤ b
  · have l := price_le (a := 5) (by decide) (le_min (by omega) ha : 5 ≤ min K a)
    have r := price_le (a := 20) (by decide) (le_min hk far)
    linarith only [up,l,r]
  rw [min_eq_right (by omega : a ≤ K), min_eq_right (by omega : b ≤ K)]
  have base := ordinary_charge a b (by omega) (by omega) (by omega)
  have c : 14535 * (4*(b:ℤ) + 4*(a:ℤ)) ≤ (14535 + bill a b) * a * b := by
    have q : 0 ≤ toll (b:ℤ) a := by unfold toll; split_ifs <;> omega
    exact base.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold bill; omega) (by omega)) (by omega))
  have aa : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have ab : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have cr : (14535:ℚ) * (4*b + 4*a) ≤ (14535 + (bill a b:ℚ)) * a * b := by exact_mod_cast c
  field_simp
  linarith only [cr]

def four (K : ℕ) (hk : 20 ≤ K) : Tariff K where
  trees := 4
  unit := 14535
  loss := 3420
  tax := bill
  budget := by decide
  scale := by decide
  positive := by decide
  taxPos := bill_pos
  outside := (price_le (a := 17) (b := K-3) (by decide) (by omega)).trans (by norm_num)
  spoke := by
    have := price_le (a := 18) (b := K - 2) (by decide) (by omega)
    linarith only [this]
  edge a b ha hb h := by
    rcases le_total a b with ab|ba
    · exact taxed_ordered K a b hk ha ab h
    · have eq : bill a b = bill b a := add_comm _ _
      rw [add_comm,eq]
      exact taxed_ordered K b a hk hb ba (by omega)

def three (K : ℕ) (hk : 14 ≤ K) : Tariff K where
  trees := 3
  unit := 19380
  loss := 5286
  tax := fun _ _ => 0
  budget := by decide
  scale := by decide
  positive := by decide
  taxPos := by simp
  outside := (price_le (a := 11) (b := K-3) (by decide) (by omega)).trans (by norm_num)
  spoke := by
    have := price_le (a := 12) (b := K - 2) (by decide) (by omega)
    linarith only [this]
  edge a b ha hb h := by
    have l := price_le (a := 5) (by decide) (le_min (by omega) ha : 5 ≤ min K a)
    have r := price_le (a := 5) (by decide) (le_min (by omega) hb : 5 ≤ min K b)
    rcases (show 8 ≤ min K a ∨ 8 ≤ min K b by omega) with hl|hr
    · have := price_le (by decide : 0 < 8) hl
      norm_num only [Int.cast_ofNat, Int.cast_zero]
      linarith only [r,this]
    · have := price_le (by decide : 0 < 8) hr
      norm_num only [Int.cast_ofNat, Int.cast_zero]
      linarith only [l,this]

end Tfb.Block
