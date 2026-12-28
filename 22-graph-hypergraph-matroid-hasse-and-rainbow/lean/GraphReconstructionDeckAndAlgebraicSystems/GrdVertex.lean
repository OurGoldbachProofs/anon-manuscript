import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- An isomorphism of cards extended by pairing the missing points.
def CardIso (G H : SimpleGraph V) (v w : V) : Prop :=
  ∃ p : Equiv.Perm V, p v = w ∧
    ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj (p a) (p b))

def SameVDeck (G H : SimpleGraph V) : Prop :=
  ∃ p : Equiv.Perm V, ∀ v, CardIso G H v (p v)

def Hypomorphic (G H : SimpleGraph V) : Prop := SameVDeck G H

def VertexReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, SameVDeck G H → Nonempty (G ≃g H)

theorem cardRefl (G : SimpleGraph V) (v : V) : CardIso G G v v :=
  ⟨Equiv.refl _, rfl, fun _ _ _ _ => Iff.rfl⟩

theorem cardSymm {G H : SimpleGraph V} {v w : V} (h : CardIso G H v w) :
    CardIso H G w v := by
  obtain ⟨p, rfl, e⟩ := h
  refine ⟨p.symm, p.symm_apply_apply v, ?_⟩
  intro a b ha hb
  simpa using (e (p.symm a) (p.symm b) (by simpa [Equiv.symm_apply_eq] using ha) (by simpa [Equiv.symm_apply_eq] using hb)).symm

theorem cardTrans {G H K : SimpleGraph V} {v w u : V} (h : CardIso G H v w)
    (k : CardIso H K w u) : CardIso G K v u := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, rfl, hq⟩ := k
  exact ⟨p.trans q, rfl, fun a b ha hb => (hp a b ha hb).trans
    (hq _ _ (p.injective.ne ha) (p.injective.ne hb))⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem fiberPermutation {V L : Type} [Fintype V] [DecidableEq L] (f g : V → L)
    (h : ∀ t, (Finset.univ.filter fun v => f v = t).card =
      (Finset.univ.filter fun v => g v = t).card) :
    ∃ p : Equiv.Perm V, ∀ v, f v = g (p v) := by
  let e (t : L) : {v // f v = t} ≃ {v // g v = t} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun v => (e (f v) ⟨v, rfl⟩).property.symm⟩

theorem labelMultiset {V L : Type} [Fintype V] (f g : V → L) :
    Finset.univ.val.map f = Finset.univ.val.map g ↔
      ∃ p : Equiv.Perm V, ∀ v, f v = g (p v) := by
  classical
  constructor
  · intro h
    apply fiberPermutation
    intro t
    have q := congrArg (Multiset.count t) h
    rw [Multiset.count_map, Multiset.count_map] at q
    simpa only [Finset.card, Finset.filter_val, eq_comm (a := t)] using q
  · rintro ⟨p, hp⟩
    have hf : f = g ∘ p := funext hp
    rw [hf, ← Multiset.map_map]
    have he : Finset.univ.val.map p = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv p)
    rw [he]

end GraphReconstructionDeckAndAlgebraicSystems
