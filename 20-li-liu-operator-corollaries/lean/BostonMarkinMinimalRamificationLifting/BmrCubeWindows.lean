import BostonMarkinMinimalRamificationLifting.BmrInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

def window (d : ℕ) (q : Fin d → ℕ) : Prop :=
  ∀ i, Nat.Prime (q i) ∧ q i % 8 = 1 ∧
    (5 + i.val)^3 < q i ∧ q i < (5 + i.val + 1)^3

theorem choose_window (h : EffectiveERHChebotarev) (d : ℕ) :
    ∃ q : Fin d → ℕ, window d q :=
  ⟨fun i => (h (5+i.val) (by omega)).choose, fun i => (h (5+i.val) (by omega)).choose_spec⟩

theorem ordered_window {d : ℕ} {q : Fin d → ℕ} (h : window d q) : StrictMono q := by
  intro i j hij
  exact ((h i).2.2.2).trans_le ((Nat.pow_le_pow_left
    (show 5+i.val+1 ≤ 5+j.val by omega) 3).trans (h j).2.2.1.le)

theorem window_lower {d : ℕ} {q : Fin d → ℕ} (h : window d q) (i : Fin d) :
    113 < q i :=
  lt_of_le_of_lt ((show 113 ≤ 5^3 by decide).trans
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) 3)) (h i).2.2.1

theorem window_upper {d : ℕ} {q : Fin d → ℕ} (h : window d q) (i : Fin d) :
    q i < (d + 5)^3 :=
  (h i).2.2.2.trans_le (Nat.pow_le_pow_left (by omega) 3)

end BostonMarkinMinimalRamificationLifting

end
