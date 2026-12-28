import CaccettaHaggkvistFlagAlgebraSystems.ChcTransBall
import CaccettaHaggkvistFlagAlgebraSystems.ChcTransMoser

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Hamidoune's short-cycle bound, for every radius. The intermediate
estimate counts vertices of each outward sphere around the specified root. -/

variable {V : Type} {A : V → V → Prop}
variable {r d : ℕ}

namespace Moser

variable {x : V} {k : ℕ}

theorem NoReturn.mono (h : NoReturn A x r) (hk : k ≤ r) : NoReturn A x k :=
  fun i hi hi' => h i hi (hi'.trans hk)

variable [Fintype V]

theorem NoReturn.rooted (h : NoReturn A x r) (hk : k < r) :
    Rooted A x (ball A x k) := by
  refine ⟨center_mem _ _ _, ?_⟩
  intro y hy he
  obtain ⟨j, hj, hw⟩ := mem_ball.mp hy
  exact h (j + 1) (by omega) (by omega) (hw.snoc he)

theorem sphere_ge (hL : Loopless A) (hT : VertexTransitive A)
    (h : NoReturn A x r) (hk : k < r) :
    (out A x).card ≤ (boundary A (ball A x k)).card :=
  expansion hL hT (h.rooted hk)

theorem ball_growth (hL : Loopless A) (hT : VertexTransitive A)
    (h : NoReturn A x r) : 1 + r * (out A x).card ≤ (ball A x r).card := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have h' := ih (h.mono (Nat.le_succ r))
    rw [Nat.succ_mul, ← Nat.add_assoc, ball, card_step]
    exact Nat.add_le_add h' (sphere_ge hL hT h (Nat.lt_succ_self r))

theorem order_bound (hL : Loopless A) (hT : VertexTransitive A)
    (h : NoReturn A x r) : r * (out A x).card < Fintype.card V := by
  have hcard := (ball_growth hL hT h).trans (Finset.card_le_univ _)
  omega

end Moser

variable [Fintype V]

/-- At the threshold every prescribed vertex supports a short return walk. -/
theorem vertexTransitive_return (x : V) (hL : Loopless A) (hT : VertexTransitive A)
    (hn : Fintype.card V ≤ r * (out A x).card) :
    ∃ k, 0 < k ∧ k ≤ r ∧ Moser.Joined A x x k := by
  by_contra h
  have hr : Moser.NoReturn A x r := fun k hk hkr hw => h ⟨k, hk, hkr, hw⟩
  exact Nat.not_le_of_lt (Moser.order_bound hL hT hr) hn

/-- The Caccetta–Häggkvist threshold for every finite, nonempty,
vertex-transitive loopless digraph. -/
theorem vertexTransitive_short (x : V) (hL : Loopless A) (hT : VertexTransitive A)
    (hd : MinOut A d) (hn : Fintype.card V ≤ r * d) : Short A r := by
  obtain ⟨k, hp, hk, f, hf, h', ha⟩ :=
    vertexTransitive_return x hL hT (hn.trans (Nat.mul_le_mul_left _ (hd x)))
  exact ⟨k, hp, hk, f, h'.trans hf.symm, ha⟩

theorem vertexTransitive_delta [Nonempty V] (hL : Loopless A) (hT : VertexTransitive A)
    (hn : Fintype.card V ≤ r * delta A) : Short A r :=
  vertexTransitive_short (Classical.arbitrary V) hL hT (minOut_delta A) hn

end Chc
