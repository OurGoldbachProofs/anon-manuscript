import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeProfile
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeRestriction
import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

def edgeAway (v : V) : EdgeFamily V := Finset.univ.filter fun e => v ∉ e

theorem edgeAway_mem (v : V) (e : Sym2 V) : e ∈ edgeAway v ↔ v ∉ e := by
  simp [edgeAway]

theorem edgeAway_move (A : EdgeFamily V) (p : Equiv.Perm V) (v : V) :
    edgeMove p (A ∩ edgeAway v) = edgeMove p A ∩ edgeAway (p v) := by
  have hr (e : Sym2 V) : p v ∈ Sym2.map p e ↔ v ∈ e := by simp [Sym2.mem_map]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨i, rfl⟩ := p.surjective a
    obtain ⟨j, rfl⟩ := p.surjective b
    change Sym2.map p s(i,j) ∈ _ ↔ Sym2.map p s(i,j) ∈ _
    rw [edgeMove_mem, Finset.mem_inter, Finset.mem_inter, edgeMove_mem, edgeAway_mem,
      edgeAway_mem, hr]

theorem edgeAway_proper {A : EdgeFamily V} (ha : ∀ v, 0 < edgeDegree A v)
    (v : V) (p : Equiv.Perm V) : ¬edgeMove p A ⊆ edgeAway v := by
  obtain ⟨u, rfl⟩ := p.surjective v
  have hd := (edgeDegree_move p A u).symm ▸ ha u
  obtain ⟨e, he, hv⟩ := (edgeDegree_pos_iff (edgeMove p A) (p u)).mp hd
  exact fun h => (edgeAway_mem _ _).mp (h he) hv

theorem edgeAway_transfer {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (ha : ∀ v, 0 < edgeDegree A v) (hb : ∀ v, 0 < edgeDegree B v)
    (v : V) (f : EdgeFamily V → ℤ) :
    (∑ p : Equiv.Perm V, f (edgeMove p A ∩ edgeAway v)) =
      ∑ p : Equiv.Perm V, f (edgeMove p B ∩ edgeAway v) :=
  edgeRestriction_proper h (edgeAway_proper ha v) (edgeAway_proper hb v) f

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- The root is retained only to identify the point missing from the card.
def edgeMark (v : V) (A : EdgeFamily V) : Set (V × EdgeFamily V) :=
  {z | ∃ p : Equiv.Perm V, (p v, edgeMove p A) = z}

theorem edgeMark_move (v : V) (A : EdgeFamily V) (p : Equiv.Perm V) :
    edgeMark (p v) (edgeMove p A) = edgeMark v A := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨p.trans q, by rw [edgeMove_trans]; rfl⟩
  · rintro ⟨q,rfl⟩
    refine ⟨p.symm.trans q, ?_⟩
    simp [edgeMove_trans, ← Equiv.trans_assoc]

theorem edgeMark_eq (v w : V) (A B : EdgeFamily V) :
    edgeMark v A = edgeMark w B ↔ ∃ p : Equiv.Perm V, p v = w ∧ edgeMove p A = B := by
  constructor
  · intro h
    have hw : (w, B) ∈ edgeMark w B := ⟨Equiv.refl V, by rw [edgeMove_refl]; rfl⟩
    rw [← h] at hw
    obtain ⟨p,hp⟩ := hw
    exact ⟨p, Prod.mk.inj hp⟩
  · rintro ⟨p,rfl,rfl⟩
    exact (edgeMark_move _ _ _).symm

variable [Fintype V] [DecidableEq V]

def edgeCardMark (A : EdgeFamily V) (v : V) := edgeMark v (A ∩ edgeAway v)

theorem edgeCardMark_move (A : EdgeFamily V) (p : Equiv.Perm V) (v : V) :
    edgeCardMark (edgeMove p A) (p v) = edgeCardMark A v := by
  rw [edgeCardMark, ← edgeAway_move, edgeMark_move, edgeCardMark]

theorem edgeCardMark_iso {G H : SimpleGraph V} {v w : V}
    (h : edgeCardMark (edgeFamily G) v = edgeCardMark (edgeFamily H) w) : CardIso G H v w := by
  obtain ⟨p,rfl,hp⟩ := (edgeMark_eq _ _ _ _).mp h
  rw [edgeAway_move] at hp
  refine ⟨p, rfl, ?_⟩
  intro a b ha hb
  have hm : Sym2.map p s(a,b) ∈ edgeAway (p v) := by
    rw [edgeAway_mem, Sym2.map_mk, Sym2.mem_iff]
    exact not_or.mpr ⟨p.injective.ne ha.symm, p.injective.ne hb.symm⟩
  have he := congrArg (fun S => Sym2.map p s(a,b) ∈ S) hp
  simp only [Finset.mem_inter, hm, and_true, edgeMove_mem] at he
  rw [Sym2.map_mk, edgeFamily_adj, edgeFamily_adj] at he
  exact Iff.of_eq he

end GraphReconstructionDeckAndAlgebraicSystems
