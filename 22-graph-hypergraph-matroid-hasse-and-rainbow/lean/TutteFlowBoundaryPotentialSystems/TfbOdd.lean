import TutteFlowBoundaryPotentialSystems.TfbManyParts
import TutteFlowBoundaryPotentialSystems.TfbPartitions
import TutteFlowBoundaryPotentialSystems.TfbSign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem signed_pairs [Nonempty V] (A : E → Finset V)
    (k : ℕ) (hk : 3 ≤ k) (odd : Odd k) (sz : ∀ e, 2 ≤ (A e).card)
    (packed : PartitionBound A k) :
    ∃ a b : E → V, (∀ e, a e ∈ A e ∧ b e ∈ A e ∧ a e ≠ b e) ∧
      SignConnected (Network.mk a b) k := by
  obtain ⟨a,b,hs,h⟩ := pair_select A k sz packed
  exact ⟨a,b,hs,tree_sign _ k hk odd ((nash_williams_tutte a b k).mp h)⟩

theorem six_edge_three (G : Network V E) (hc : EdgeConnected G 6) :
    GroupConnected G (ZMod 3) := by
  rcases isEmpty_or_nonempty V with empty | ne
  · intro b _
    exact ⟨0, fun e => empty.elim (G.src e), funext fun v => empty.elim v⟩
  exact three_group _ ((nash_williams_tutte _ _ 3).mp (even_edge_partition G 3 hc))

theorem odd_sign (G : Network V E) (k : ℕ) (hk : 3 ≤ k) (odd : Odd k)
    (hc : EdgeConnected G (2*k-2)) (gap : Gap G 0 (Many.threshold k)) :
    SignConnected G k := by
  classical
  by_cases eq : k = 3
  · subst k
    intro b bal
    obtain ⟨d,hd⟩ := (mod_three_iff G b).mpr (li_li G hc gap b bal)
    exact ⟨_,fun e => by split <;> simp,hd⟩
  have big : 5 ≤ k := by obtain ⟨n,h⟩ := odd; omega
  rcases isEmpty_or_nonempty V with empty | ne
  · intro b _
    exact ⟨0,fun e => empty.elim (G.src e),funext fun v => empty.elim v⟩
  exact tree_sign G k hk odd ((nash_williams_tutte _ _ k).mp (Many.tree_bound hc big odd gap))

theorem five_sign (G : Network V E) (hc : EdgeConnected G 8) (gap : Gap G 0 20) :
    SignConnected G 5 := odd_sign G 5 (by decide) (by decide) hc gap

end Tfb
