import TutteFlowBoundaryPotentialSystems.TfbCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V : Type} [DecidableEq V]

noncomputable def flowPoly : List (V × V) → Polynomial ℤ
  | [] => 1
  | (u,v) :: l =>
    if u = v then (Polynomial.X - 1) * flowPoly l
    else flowPoly (l.map (squash u v)) - flowPoly l
termination_by l => l.length
decreasing_by all_goals simp

variable [Fintype V] (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem flow_poly_eval (l : List (V × V)) :
    (flowPoly l).eval (Fintype.card A : ℤ) = (labelCount l (0 : V → A) : ℤ) := by
  suffices hp : ∀ n : ℕ, ∀ a : List (V × V), a.length = n →
      (flowPoly a).eval (Fintype.card A : ℤ) = (labelCount a (0 : V → A) : ℤ) from
    hp _ l rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    rw [List.length_eq_zero_iff.mp ha, flowPoly, Polynomial.eval_one]
    simp [labelCount]
  | succ n ih =>
    intro a ha
    cases a with
    | nil => simp at ha
    | cons p l =>
      obtain ⟨u,v⟩ := p
      have hl : l.length = n := Nat.succ.inj ha
      rw [flowPoly]
      by_cases he : u = v
      · subst v
        rw [ite_eq_left rfl, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, ih l hl, loop_count, Nat.cast_mul,
          Nat.cast_sub (show 1 ≤ Fintype.card A from Fintype.card_pos), Nat.cast_one]
      · have h0 : merge u v (0 : V → A) = 0 := by
          funext w
          simp [merge, col, point]
        have hc := deletion_contraction u v he l (0 : V → A)
        rw [h0] at hc
        rw [ite_eq_right he, Polynomial.eval_sub, ih (l.map (squash u v)) (by rw [List.length_map, hl]),
          ih l hl, ← hc, Nat.cast_add, add_sub_cancel_right]

end Tfb
