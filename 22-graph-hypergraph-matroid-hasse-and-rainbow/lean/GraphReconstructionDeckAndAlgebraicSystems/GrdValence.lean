import GraphReconstructionDeckAndAlgebraicSystems.GrdKelly
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

noncomputable def link (G : SimpleGraph V) (a b : V) : ℕ := by
  classical
  exact if G.Adj a b then 1 else 0

theorem link_one (G : SimpleGraph V) (a b : V) : link G a b = 1 ↔ G.Adj a b := by
  classical
  simp [link]

theorem link_congr {G H : SimpleGraph V} {a b c d : V}
    (h : G.Adj a b ↔ H.Adj c d) : link G a b = link H c d := by
  classical
  simp [link, h]

theorem link_flip (G : SimpleGraph V) (a b : V) : link G a b = link G b a :=
  link_congr (G.adj_comm _ _)

theorem link_self (G : SimpleGraph V) (a : V) : link G a a = 0 := by
  classical
  simp [link]

variable [Fintype V]

noncomputable def valence (G : SimpleGraph V) (a : V) : ℕ := ∑ b, link G a b

noncomputable def dartMass (G : SimpleGraph V) : ℕ := ∑ a, valence G a

theorem valence_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    valence G v = G.degree v := by
  classical
  have e (w : V) : link G v w = if G.Adj v w then 1 else 0 := by
    by_cases h : G.Adj v w <;> simp [link, h]
  simp [valence, e, Finset.sum_boole, SimpleGraph.degree,
    SimpleGraph.neighborFinset_eq_filter]

theorem dartMass_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    dartMass G = 2 * G.edgeFinset.card := by
  simp only [dartMass, valence_degree, SimpleGraph.sum_degrees_eq_twice_card_edges]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def residual (G : SimpleGraph V) (v a : V) : ℕ :=
  ∑ b, if b = v then 0 else link G a b

noncomputable def cardMass (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ a, if a = v then 0 else residual G v a

theorem restorePoint (g : V → ℕ) (v : V) :
    (∑ b, if b = v then 0 else g b) + g v = ∑ b, g b := by
  conv_lhs => rhs; rw [← Fintype.sum_ite_eq' v g]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by by_cases e : b = v <;> simp [e]

theorem valence_restore (G : SimpleGraph V) (v a : V) :
    residual G v a + link G a v = valence G a := restorePoint (link G a) v

theorem cardMass_restore (G : SimpleGraph V) (v : V) :
    cardMass G v + valence G v + valence G v = dartMass G := by
  have e : residual G v v = valence G v := by
    simpa only [link_self, Nat.add_zero] using valence_restore G v v
  have h := restorePoint (residual G v) v
  rw [e] at h
  unfold cardMass
  rw [h]
  unfold dartMass
  change _ + (∑ b, link G v b) = _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [link_flip G v a, valence_restore]

theorem cardMass_paired {G H : SimpleGraph V} {v w : V} (h : CardIso G H v w) :
    cardMass G v = cardMass H w := by
  obtain ⟨p, rfl, e⟩ := h
  apply Fintype.sum_equiv p
  intro a
  simp only [Equiv.apply_eq_iff_eq]
  split
  · rfl
  · rename_i ha
    apply Fintype.sum_equiv p
    intro b
    simp only [Equiv.apply_eq_iff_eq]
    split
    · rfl
    · rename_i hb
      exact link_congr (e a b ha hb)

end GraphReconstructionDeckAndAlgebraicSystems
