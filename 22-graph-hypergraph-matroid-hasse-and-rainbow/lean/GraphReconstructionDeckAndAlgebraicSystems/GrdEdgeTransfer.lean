import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- A statistic constant on labelled copies descends to an ordinary sum over cards.
theorem edgePile_transfer_invariant {S T : EdgeFamily V} (h : edgePile S = edgePile T)
    (f : EdgeFamily V → ℤ) (hf : ∀ p U, f (edgeMove p U) = f U) :
    (∑ e ∈ S, f (S.erase e)) = ∑ e ∈ T, f (T.erase e) := by
  have hall (A : EdgeFamily V) (p : Equiv.Perm V) :
      (∑ e ∈ edgeMove p A, f ((edgeMove p A).erase e)) = ∑ e ∈ A, f (A.erase e) := by
    rw [edgeMove, Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ => by rw [← Finset.map_erase]; exact hf p _
  have he := edgePile_transfer h f
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.factorial_pos _).ne') he

theorem edgePile_transfer_nat {S T : EdgeFamily V} (h : edgePile S = edgePile T)
    (f : EdgeFamily V → ℕ) (hf : ∀ p U, f (edgeMove p U) = f U) :
    (∑ e ∈ S, f (S.erase e)) = ∑ e ∈ T, f (T.erase e) := by
  have he := edgePile_transfer_invariant h (fun U => (f U : ℤ))
    (fun p U => congrArg Nat.cast (hf p U))
  exact_mod_cast he

theorem edgePile_transfer_count {S T : EdgeFamily V} (h : edgePile S = edgePile T)
    (P : EdgeFamily V → Prop) [DecidablePred P] (hp : ∀ p U, P (edgeMove p U) ↔ P U) :
    (S.filter fun e => P (S.erase e)).card = (T.filter fun e => P (T.erase e)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact edgePile_transfer_nat h (fun U => if P U then 1 else 0) fun p U => by simp [hp]

end GraphReconstructionDeckAndAlgebraicSystems
