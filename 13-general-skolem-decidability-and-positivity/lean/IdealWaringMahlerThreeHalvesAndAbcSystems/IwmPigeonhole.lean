module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem bins {B : ℕ} (hB : 0 < B) (f : ℕ → ℝ)
    (h : ∀ i, 0 ≤ f i ∧ f i < 1) :
    ∃ i j : ℕ, i < j ∧ j ≤ B ∧ (B:ℝ) * |f j - f i| < 1 := by
  let g : Fin (B+1) → Fin B := fun i =>
    ⟨⌊(B:ℝ) * f i.val⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (h _).1)).mpr
      (mul_lt_of_lt_one_right (by positivity) (h _).2)⟩
  have pair : ∃ i j, i < j ∧ g i = g j := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact ⟨i,j,hl,he⟩
    · exact ⟨j,i,hl,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := pair
  have eq : ⌊(B:ℝ)*f i⌋₊ = ⌊(B:ℝ)*f j⌋₊ := congrArg Fin.val he
  have hi := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (h i).1)
  have hj := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (h j).1)
  have ti := Nat.lt_floor_add_one ((B:ℝ)*f i)
  have tj := Nat.lt_floor_add_one ((B:ℝ)*f j)
  rw [eq] at hi ti
  refine ⟨i,j,hij,Nat.le_of_lt_succ j.isLt,?_⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, mul_sub, abs_lt]
  constructor <;> linarith

theorem nat_near {a b : ℕ} (h : |(a:ℝ)-b| < 1) : a = b := by
  rw [abs_lt] at h
  have h1 : a < b + 1 := by exact_mod_cast (by linarith : (a:ℝ) < b+1)
  have h2 : b < a + 1 := by exact_mod_cast (by linarith : (b:ℝ) < a+1)
  omega

end Iwm
