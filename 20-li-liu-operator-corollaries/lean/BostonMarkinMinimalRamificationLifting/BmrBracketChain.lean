import Mathlib.GroupTheory.Nilpotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

def ladder (x y : G) (i : ℕ) : G := Nat.rec x (fun _ v => ⁅v,y⁆) i

theorem ladder_zero (x y : G) : ladder x y 0 = x := rfl

theorem ladder_succ (x y : G) (n : ℕ) :
    ladder x y (n+1) = ⁅ladder x y n,y⁆ := rfl

theorem ladder_map (f : G →* H) (x y : G) (n : ℕ) :
    f (ladder x y n) = ladder (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ladder_succ, map_commutatorElement, ih, ladder_succ]

theorem ladder_mem (x y : G) (i : ℕ) :
    ladder x y i ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => exact Subgroup.mem_top _
  | succ i ih => exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)

theorem ladder_forces [Group.IsNilpotent G] (x y : G) (n : ℕ)
    (h : ladder x y n ≠ 1) : n < Group.nilpotencyClass G := by
  by_contra! hn
  have ht := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hn)
  have hg := ladder_mem x y n
  rw [ht] at hg
  exact h (Subgroup.mem_bot.mp hg)

end BostonMarkinMinimalRamificationLifting

end
