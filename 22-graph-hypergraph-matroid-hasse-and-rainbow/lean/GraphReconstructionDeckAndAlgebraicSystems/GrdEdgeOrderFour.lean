import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeSwitch
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem edgeFour_degree_iso (hn : Fintype.card V = 4) (p : Equiv.Perm V)
    (hv : ∀ a, valence G a = valence H (p a)) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ :=
    Finset.card_eq_four.mp ((Finset.card_univ (α := V)).trans hn)
  have casesV (v : V) : v = a ∨ v = b ∨ v = c ∨ v = d := by
    simpa [he] using Finset.mem_univ v
  have h (v : V) := edgeValence_balanced p hv v
  simp only [he, Finset.sum_insert (show a ∉ ({b,c,d} : Finset V) by simp [hab,hac,had]),
    Finset.sum_insert (show b ∉ ({c,d} : Finset V) by simp [hbc,hbd]),
    Finset.sum_pair hcd] at h
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  rw [link_flip G b a, link_flip H (p b) (p a)] at hb
  rw [link_flip G c a, link_flip H (p c) (p a), link_flip G c b, link_flip H (p c) (p b)] at hc
  rw [link_flip G d a, link_flip H (p d) (p a), link_flip G d b, link_flip H (p d) (p b),
    link_flip G d c, link_flip H (p d) (p c)] at hd
  simp only [link_self, zero_add, add_zero, ← add_assoc] at ha hb hc hd
  exact edgeFour_realign casesV hab hac had hbc hbd hcd p ha hb hc hd

theorem edgeOrderFour (hn : Fintype.card V = 4) (G : SimpleGraph V) : VertexReconstructible G := by
  intro H h
  obtain ⟨p,hp⟩ := edgeOrder_match (by omega) h
  exact edgeFour_degree_iso hn p hp

theorem edgeSmallOrders (h₁ : 3 ≤ Fintype.card V) (h₂ : Fintype.card V ≤ 4)
    (G : SimpleGraph V) : VertexReconstructible G := by
  rcases show Fintype.card V = 3 ∨ Fintype.card V = 4 by omega with h|h
  · exact edgeOrderThree h G
  · exact edgeOrderFour h G

end GraphReconstructionDeckAndAlgebraicSystems
