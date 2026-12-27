import ListEdgeColoringPfaffianAndBurnsideSystems.LecTwinShorten
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompletePaint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {d p : ℕ}

theorem normalized_sign (hd : Odd d) (c : Complete.Coloring d) :
    (Sign.vertexSign c.property : ℤ) = Rounds.weight (Complete.normalize c) := by
  rw [Complete.local_sign, Complete.palette_parity _ hd, one_mul]
  exact map_prod (Units.coeHom ℤ) _ _

theorem shortened_weight (hd : Odd d) (r : Square d) :
    squareWeight r = -Rounds.weight (Complete.normalize (readSquare r)) := by
  have h := square_weight (readSquare r)
  rw [fill_read, normalized_sign hd, hd.neg_one_pow, mul_neg_one] at h
  exact h

variable [NeZero p]

/-- The only sign incurred by insertion of the diagonal is minus one.
There is no dependence on the relabelling fixing the dummy. -/
theorem board_sum_explicit (e : V p ≃ Vertex d) (he : e (.inr 0) = none) (hd : Odd d) :
    (∑ c : Board p, weight c) = -((d.factorial : ℤ) * Rounds.signed (Fin d)) := by
  let split := ((boardEquiv e he).trans (squareEquiv d)).trans (Complete.splitColor d)
  calc
    _ = ∑ z : Equiv.Perm (Fin d) × Rounds (Fin d), -Rounds.weight z.2 := by
      apply Fintype.sum_equiv split
      intro c
      exact (toSquare_weight e he c).symm.trans (shortened_weight hd _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Equiv.Perm (Fin d), ∑ r : Rounds (Fin d), -Rounds.weight r) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Finset.sum_neg_distrib, nsmul_eq_mul, mul_neg, Rounds.signed]

theorem odd_pred_double (p : ℕ) [NeZero p] : Odd (2 * p - 1) := by
  rw [Nat.odd_iff]
  have := NeZero.ne p
  omega

theorem board_sum (p : ℕ) [NeZero p] :
    (∑ c : Board p, weight c) =
      -(((2 * p - 1).factorial : ℤ) * Rounds.signed (Fin (2 * p - 1))) := by
  obtain ⟨e, he⟩ := pointed_vertices p
  exact board_sum_explicit e he (odd_pred_double p)

theorem board_nonzero_iff :
    (∑ c : Board p, weight c) ≠ 0 ↔ Rounds.signed (Fin (2 * p - 1)) ≠ 0 := by
  rw [board_sum, neg_ne_zero, mul_ne_zero_iff]
  exact and_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem board_paint_nezero (h : (∑ c : Board p, weight c) ≠ 0) :
    ∀ k : ℕ, Complete.Thresholds (2 * p - 1) k := by
  have ho : Odd (Fintype.card (Fin (2 * p - 1))) := by
    rw [Fintype.card_fin]
    exact odd_pred_double p
  intro k
  simpa only [Fintype.card_fin] using
    Complete.thresholds_of_signed ho (board_nonzero_iff.mp h) k

omit [NeZero p] in
theorem board_paint {p : ℕ} [Fact p.Prime] (h : (∑ c : Board p, weight c) ≠ 0) :
    ∀ k : ℕ, Complete.Thresholds (2 * p - 1) k :=
  board_paint_nezero h

end Lec.Layers
