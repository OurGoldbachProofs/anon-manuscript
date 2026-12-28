import GracefulTreeLabelingAndDecompositions.GtlClawExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- Starting with any two ranks, successive star sizes are adjacent rank
-- sums plus two. The designated leaves are linked in path order.
inductive FireSequence : {V : Type} → SimpleGraph V → V → ℕ → ℕ → Prop where
  | start (r s : ℕ) : FireSequence (SimpleGraph.starGraph (0 : Fin (r+s+2)))
      (tip r s) (r+s+1) s
  | step {V : Type} [Fintype V] {G : SimpleGraph V} {a : V} {m r : ℕ} (s : ℕ) :
      FireSequence G a m r →
      FireSequence (nextStar G a r s) (Sum.inr (tip r s)) (m+(r+s+1)+1) s

theorem ranked_firecracker {a : V} {r : ℕ} (h : FireSequence G a m r) :
    ∃ g, IsGraceful G m g ∧ g a = r := by
  induction h with
  | start r s => exact star_seed r s
  | step s _ ih =>
    obtain ⟨_,t,e⟩ := ih
    exact star_step t e s

theorem fire_connected {a : V} {r : ℕ} (h : FireSequence G a m r) : G.Connected := by
  induction h with
  | start r s => exact SimpleGraph.connected_starGraph _
  | step s _ ih => exact bridge_connected ih (SimpleGraph.connected_starGraph _) _ _

theorem fire_card {a : V} {r : ℕ} (h : FireSequence G a m r) :
    Nat.card V = m+1 := by
  induction h with
  | start r s => simp
  | @step A _ _ _ l k s _ ih =>
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
    rw [Nat.card_eq_fintype_card] at ih
    omega

theorem fire_tree [Fintype V] {a : V} {r : ℕ} (h : FireSequence G a m r) :
    G.IsTree := by
  obtain ⟨_,t,_⟩ := ranked_firecracker h
  exact t.tree (Nat.card_eq_fintype_card.symm.trans (fire_card h)) (fire_connected h)

end GracefulTreeLabelingAndDecompositions
