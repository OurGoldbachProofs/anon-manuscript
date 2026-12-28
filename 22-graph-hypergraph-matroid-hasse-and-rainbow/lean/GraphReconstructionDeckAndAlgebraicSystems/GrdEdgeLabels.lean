import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- Unordered pairs avoid an orientation factor in every counting identity.
abbrev EdgeFamily (V : Type) := Finset (Sym2 V)

def edgeMove (p : Equiv.Perm V) (S : EdgeFamily V) : EdgeFamily V :=
  S.map p.toEmbedding.sym2Map

theorem edgeMove_mem (p : Equiv.Perm V) (S : EdgeFamily V) (e : Sym2 V) :
    Sym2.map p e ∈ edgeMove p S ↔ e ∈ S :=
  Finset.mem_map' p.toEmbedding.sym2Map

theorem edgeMove_refl (S : EdgeFamily V) : edgeMove (Equiv.refl V) S = S := by
  ext e
  simpa only [Equiv.coe_refl, Sym2.map_id, id_eq] using edgeMove_mem (Equiv.refl V) S e

theorem edgeMove_trans (p q : Equiv.Perm V) (S : EdgeFamily V) :
    edgeMove q (edgeMove p S) = edgeMove (p.trans q) S := by
  unfold edgeMove
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun e => Sym2.map_map (f := p) (g := q) e

theorem edgeMove_size (p : Equiv.Perm V) (S : EdgeFamily V) :
    (edgeMove p S).card = S.card := Finset.card_map _

variable [Fintype V]

noncomputable def edgeFamily (G : SimpleGraph V) : EdgeFamily V := by
  classical
  exact G.edgeFinset

theorem edgeFamily_adj (G : SimpleGraph V) (v w : V) :
    s(v,w) ∈ edgeFamily G ↔ G.Adj v w := by
  classical
  exact SimpleGraph.mem_edgeFinset

theorem edgeFamily_iso_iff (G H : SimpleGraph V) :
    Nonempty (G ≃g H) ↔ ∃ p : Equiv.Perm V, edgeMove p (edgeFamily G) = edgeFamily H := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, ?_⟩
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨x, rfl⟩ := f.surjective a
      obtain ⟨y, rfl⟩ := f.surjective b
      change Sym2.map f.toEquiv s(x,y) ∈ _ ↔ _
      rw [edgeMove_mem, edgeFamily_adj, edgeFamily_adj]
      exact f.map_rel_iff.symm
  · rintro ⟨p, h⟩
    refine ⟨⟨p, ?_⟩⟩
    intro a b
    rw [← edgeFamily_adj, ← h, ← edgeFamily_adj]
    exact edgeMove_mem p _ s(a,b)

end GraphReconstructionDeckAndAlgebraicSystems
