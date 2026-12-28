import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpIteration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! The full outgoing cut contributes the entire size of one copy at
each level. Summing these contributions gives the exact finite degree. -/

namespace Sharp

def geometric (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (r + 1) ^ k + geometric r k

theorem geometric_identity (r k : ℕ) : r * geometric r k + 1 = (r + 1) ^ k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric, Nat.mul_add, Nat.add_assoc, ih, Nat.pow_succ', Nat.add_mul, Nat.one_mul]

theorem geometric_eq {r : ℕ} (hr : 0 < r) (k : ℕ) :
    geometric r k = ((r + 1) ^ k - 1) / r := by
  rw [← geometric_identity, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hr]

theorem tower_regular {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Regular (tower r k) (geometric r k) := by
  induction k with
  | zero =>
    intro x
    have he : out (tower r 0) x = ∅ := by
      ext y
      simp [tower]
    rw [he]
    rfl
  | succ k ih =>
    have hc : 1 < r + 1 := by omega
    have h := blowup_regular (circ_loopless hc) (circ_regular hc) ih
    rw [words_card, Nat.one_mul] at h
    exact h

theorem tower_delta {r : ℕ} (hr : 0 < r) (k : ℕ) :
    delta (tower r k) = ((r + 1) ^ k - 1) / r := by
  rw [← geometric_eq hr]
  have hd := tower_regular hr k
  exact Nat.le_antisymm ((minOut_delta _ (fill r k)).trans (hd _).le)
    ((minOut_iff _).mp fun x => (hd x).ge)

theorem tower_exact {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    Oriented (tower r k) ∧ VertexTransitive (tower r k) ∧ ¬ Short (tower r k) r ∧
      r * delta (tower r k) + 1 = Fintype.card (Words r k) := by
  refine ⟨tower_oriented hr k, tower_transitive _ _, tower_no_short _ _, ?_⟩
  have hp : 0 < r := by omega
  rw [words_card, tower_delta hp, ← geometric_eq hp, geometric_identity]

theorem iterated_four_cycle (k : ℕ) :
    Oriented (tower 3 k) ∧ ¬ Triangle (tower 3 k) ∧
      Fintype.card (Words 3 k) = 4 ^ k ∧ delta (tower 3 k) = (4 ^ k - 1) / 3 :=
  ⟨tower_oriented (by decide) k, tower_no_triangle k, words_card _ _,
    tower_delta (by decide) k⟩

end Sharp

end Chc
