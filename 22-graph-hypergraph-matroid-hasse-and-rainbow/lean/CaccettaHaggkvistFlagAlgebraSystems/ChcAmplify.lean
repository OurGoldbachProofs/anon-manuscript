import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveThreshold
import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpProjection
import CaccettaHaggkvistFlagAlgebraSystems.ChcCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Passing to a lexicographic square decreases any positive deficit below
the numerator of the density bound. This avoids a limit argument. -/
theorem deficit_induction (m : ℕ) :
    ∀ {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop},
      Oriented A → ¬ Triangle A →
      68487 * Fintype.card V = 200000 * delta A + m → 68487 ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ A ho ht he
    by_contra! h
    have hb := Sharp.blowup_oriented ho ho
    have hn := (short_three_iff ho).not.mpr ht
    have htb := (short_three_iff hb).not.mp (Sharp.no_short_blowup hn hn)
    have ep := five_density hb htb
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ep.le
    have hlow := ih k
    have hlt : k < m := by
      rw [Fintype.card_prod, Sharp.blowup_delta ho.loopless] at hk
      have hpos := Fintype.card_pos (α := V)
      have hone := Nat.mul_lt_mul_of_pos_right h hpos
      nlinarith only [hone,hk,he,congrArg (fun a => a * Fintype.card V) he]
    exact (h.not_ge ((hlow hlt hb htb hk).trans hlt.le))

variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop}

theorem finite_correction (ho : Oriented A) (ht : ¬ Triangle A) :
    200000 * delta A + 68487 ≤ 68487 * Fintype.card V := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (five_density ho ht).le
  have := deficit_induction m ho ht hm
  omega

theorem triangle_small (ho : Oriented A) (hn : Fintype.card V ≤ 38)
    (hd : Fintype.card V ≤ 3 * delta A) : Triangle A := by
  by_contra ht
  have := finite_correction ho ht
  omega

theorem digraph_short (h : 200000 * delta A + 68487 > 68487 * Fintype.card V) :
    Short A 3 := by
  by_contra hn
  have ho : Oriented A := fun _ _ e e' => hn (IndTwo.pair_return (by decide) e e')
  exact h.not_ge (finite_correction ho ((short_three_iff ho).not.mp hn))

theorem digraph_small (hn : Fintype.card V ≤ 38)
    (hd : Fintype.card V ≤ 3 * delta A) : Short A 3 :=
  digraph_short (by omega)

end Chc
