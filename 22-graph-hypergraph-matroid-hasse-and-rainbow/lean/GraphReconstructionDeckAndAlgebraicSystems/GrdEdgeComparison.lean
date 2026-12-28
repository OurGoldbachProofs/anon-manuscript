import GraphReconstructionDeckAndAlgebraicSystems.GrdDegreeDeck
import GraphReconstructionDeckAndAlgebraicSystems.GrdExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V}

def EdgeAgreement (G H : SimpleGraph V) (p : Equiv.Perm V) (a b : V) : Prop :=
  link G a b = link H (p a) (p b)

theorem edgeAgreement_flip {p : Equiv.Perm V} {a b : V}
    (h : EdgeAgreement G H p a b) : EdgeAgreement G H p b a := by
  rw [EdgeAgreement, link_flip G, link_flip H]
  exact h

theorem edgeAgreement_loop (p : Equiv.Perm V) (a : V) : EdgeAgreement G H p a a := by
  rw [EdgeAgreement, link_self, link_self]

theorem edgeAgreement_iso (p : Equiv.Perm V) (h : ∀ a b, EdgeAgreement G H p a b) :
    Nonempty (G ≃g H) := by
  refine ⟨⟨p, ?_⟩⟩
  intro a b
  have he := h a b
  change H.Adj (p a) (p b) ↔ _
  rw [← link_one, ← link_one, ← (show link G a b = link H (p a) (p b) from he)]

variable [Fintype V]

theorem edgeValence_balanced (p : Equiv.Perm V) (hv : ∀ a, valence G a = valence H (p a))
    (a : V) : (∑ b, link G a b) = ∑ b, link H (p a) (p b) := by
  rw [Equiv.sum_comp p]
  exact hv a

theorem edgeOrder_match (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) :
    ∃ p : Equiv.Perm V, ∀ a, valence G a = valence H (p a) :=
  (labelMultiset _ _).mp (degreeSequence hn h)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem edgeThree_degree_iso (hn : Fintype.card V = 3) (p : Equiv.Perm V)
    (hv : ∀ a, valence G a = valence H (p a)) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ :=
    Finset.card_eq_three.mp ((Finset.card_univ (α := V)).trans hn)
  have h (v : V) := edgeValence_balanced p hv v
  simp only [he, Finset.sum_insert (show a ∉ ({b,c} : Finset V) by simp [hab,hac]),
    Finset.sum_pair hbc] at h
  have ha := h a
  have hb := h b
  have hc := h c
  rw [link_flip G b a, link_flip H (p b) (p a)] at hb
  rw [link_flip G c a, link_flip H (p c) (p a), link_flip G c b, link_flip H (p c) (p b)] at hc
  simp only [link_self] at ha hb hc
  have e₁ : EdgeAgreement G H p a b := by unfold EdgeAgreement; omega
  have e₂ : EdgeAgreement G H p a c := by unfold EdgeAgreement; omega
  have e₃ : EdgeAgreement G H p b c := by unfold EdgeAgreement; omega
  have casesV (v : V) : v = a ∨ v = b ∨ v = c := by
    simpa [he] using Finset.mem_univ v
  apply edgeAgreement_iso p
  intro x y
  rcases casesV x with rfl|rfl|rfl <;> rcases casesV y with rfl|rfl|rfl <;>
    first | exact edgeAgreement_loop _ _ | assumption | apply edgeAgreement_flip; assumption

theorem edgeOrderThree (hn : Fintype.card V = 3) (G : SimpleGraph V) : VertexReconstructible G := by
  intro H h
  obtain ⟨p,hp⟩ := edgeOrder_match (by omega) h
  exact edgeThree_degree_iso hn p hp

end GraphReconstructionDeckAndAlgebraicSystems
