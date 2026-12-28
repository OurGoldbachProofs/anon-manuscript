import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpCirculant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! A positive closed walk winds around the circle at least once. -/

namespace Sharp

variable {n d k r : ℕ}

theorem arc_joined {V : Type} {A : V → V → Prop} {x y : V} (h : A x y) :
    Moser.Joined A x y 1 := (Moser.joined_zero.mpr rfl).snoc h

theorem winding {x y : Fin n} (h : Moser.Joined (circ n d) x y k) :
    ∃ t, k ≤ t ∧ t ≤ k * d ∧ x.val + t ≡ y.val [MOD n] := by
  induction k generalizing y with
  | zero =>
    obtain rfl := Moser.joined_zero.mp h
    exact ⟨0, le_rfl, Nat.zero_le _, Nat.ModEq.refl _⟩
  | succ k ih =>
    obtain ⟨z, hj, t, hp, ht, he⟩ := Moser.joined_succ.mp h
    obtain ⟨s, hl, hu, hm⟩ := ih hj
    refine ⟨s + t, Nat.add_le_add hl hp, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hu ht
    · rw [← Nat.add_assoc]
      exact (hm.add_right _).trans he

theorem order_le_of_closed {x : Fin n} (hk : 0 < k)
    (h : Moser.Joined (circ n d) x x k) : n ≤ k * d := by
  obtain ⟨t, hl, hu, hm⟩ := winding h
  have h0 : t ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' x.val hm
  exact (Nat.le_of_dvd (lt_of_lt_of_le hk hl) (Nat.modEq_zero_iff_dvd.mp h0)).trans hu

theorem order_le_of_short (h : Short (circ n d) r) : n ≤ r * d := by
  obtain ⟨k, hk, hr, f, hf, ha⟩ := h
  have hj : Moser.Joined (circ n d) (f 0) (f 0) k := ⟨f, rfl, hf, ha⟩
  exact (order_le_of_closed hk hj).trans (Nat.mul_le_mul_right _ hr)

theorem circ_short_iff (hd : d < n) :
    Short (circ n d) r ↔ n ≤ r * d := by
  refine ⟨order_le_of_short, ?_⟩
  intro h
  exact vertexTransitive_short (⟨0, Nat.zero_lt_of_lt hd⟩ : Fin n)
    (circ_loopless hd) (circ_transitive _ _) (fun x => (circ_regular hd x).ge)
    (by rw [Fintype.card_fin]; exact h)

theorem circ_oriented (h : 2 * d < n) : Oriented (circ n d) := by
  intro x y hxy hyx
  exact h.not_ge (order_le_of_closed (k := 2) (by decide) ((arc_joined hxy).snoc hyx))

theorem circ_no_triangle (h : 3 * d < n) : ¬ Triangle (circ n d) := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  exact h.not_ge (order_le_of_closed (k := 3) (by decide)
    (((arc_joined hxy).snoc hyz).snoc hzx))

end Sharp

end Chc
