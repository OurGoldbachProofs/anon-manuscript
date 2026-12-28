import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpWinding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Exact finite sharpness and the extremal value in the vertex-transitive class. -/

namespace Sharp

variable {n r : ℕ}

/-- Largest integer strictly below n/r for n,r positive. -/
def target (n r : ℕ) : ℕ := (n - 1) / r

def exampleGraph (n r : ℕ) : Fin n → Fin n → Prop := circ n (target n r)

theorem target_lt (hn : 0 < n) (r : ℕ) : target n r < n :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

theorem target_lower (hn : 0 < n) (r : ℕ) : r * target n r < n :=
  lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)

theorem target_upper (n : ℕ) (hr : 0 < r) : n ≤ r * (target n r + 1) := by
  have h := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self ((n - 1) / r))
  rw [Nat.mul_comm, Nat.succ_eq_add_one] at h
  unfold target
  omega

theorem example_regular (hn : 0 < n) (r : ℕ) :
    Regular (exampleGraph n r) (target n r) := circ_regular (target_lt hn r)

theorem example_delta [NeZero n] (r : ℕ) :
    delta (exampleGraph n r) = (n - 1) / r := by
  have hd := example_regular (NeZero.pos n) r
  exact Nat.le_antisymm ((minOut_delta _ 0).trans (hd _).le)
    ((minOut_iff _).mp fun x => (hd x).ge)

theorem example_oriented (hn : 0 < n) (hr : 2 ≤ r) : Oriented (exampleGraph n r) :=
  circ_oriented (lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) (target_lower hn r))

theorem example_no_short (hn : 0 < n) (r : ℕ) : ¬ Short (exampleGraph n r) r :=
  fun h => (target_lower hn r).not_ge (order_le_of_short h)

theorem sharp_every_order (hn : 0 < n) (hr : 2 ≤ r) :
    ∃ A : Fin n → Fin n → Prop, Oriented A ∧ VertexTransitive A ∧
      Regular A ((n - 1) / r) ∧ ¬ Short A r :=
  ⟨exampleGraph n r, example_oriented hn hr, circ_transitive _ _,
    example_regular hn r, example_no_short hn r⟩

theorem triangle_every_order (hn : 0 < n) :
    ∃ A : Fin n → Fin n → Prop, Oriented A ∧ VertexTransitive A ∧
      Regular A ((n - 1) / 3) ∧ ¬ Triangle A :=
  ⟨exampleGraph n 3, example_oriented hn (by decide), circ_transitive _ _,
    example_regular hn 3, circ_no_triangle (target_lower hn 3)⟩

/-- Exact attainable minimum-degree constraints in the transitive class. -/
theorem transitive_feasible_iff {d : ℕ} (hn : 0 < n) (hr : 2 ≤ r) :
    (∃ A : Fin n → Fin n → Prop, Oriented A ∧ VertexTransitive A ∧
      MinOut A d ∧ ¬ Short A r) ↔ d ≤ (n - 1) / r := by
  constructor
  · rintro ⟨A, ha, ht, hd, hs⟩
    by_contra h
    have hb := (target_upper n (show 0 < r by omega)).trans
      (Nat.mul_le_mul_left r (show target n r + 1 ≤ d from Nat.lt_of_not_ge h))
    exact hs (vertexTransitive_short ⟨0, hn⟩ ha.loopless ht hd
      (by rw [Fintype.card_fin]; exact hb))
  · intro hd
    obtain ⟨A, ha, ht, hreg, hs⟩ := sharp_every_order hn hr
    exact ⟨A, ha, ht, fun x => hd.trans (hreg x).ge, hs⟩

end Sharp

end Chc
