import Mathlib.GroupTheory.Nilpotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G H : Type} [Group G] [Group H]

def iterBracket (x y : G) (i : ℕ) : G := Nat.rec x (fun _ v => (commutatorElement.bracket (v) (y))) i

theorem iterBracket_zero (x y : G) : iterBracket x y 0 = x := rfl

theorem iterBracket_succ (x y : G) (n : ℕ) :
    iterBracket x y (n+1) = (commutatorElement.bracket (iterBracket x y n) (y)) := rfl

theorem iterBracket_map (f : G →* H) (x y : G) (n : ℕ) :
    f (iterBracket x y n) = iterBracket (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterBracket_succ, map_commutatorElement, ih, iterBracket_succ]

theorem iterBracket_mem (x y : G) (i : ℕ) :
    iterBracket x y i ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => exact Subgroup.mem_top _
  | succ i ih => exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)

theorem iterBracket_forces [Group.IsNilpotent G] (x y : G) (n : ℕ)
    (h : iterBracket x y n ≠ 1) : n < Group.nilpotencyClass G := by
  by_contra! hn
  have ht := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hn)
  have hg := iterBracket_mem x y n
  rw [ht] at hg
  exact h (Subgroup.mem_bot.mp hg)

end LabuteMildnessAndTameGaloisSystems

end
