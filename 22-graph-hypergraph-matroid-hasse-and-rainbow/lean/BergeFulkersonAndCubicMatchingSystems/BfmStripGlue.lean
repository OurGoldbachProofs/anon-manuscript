import BergeFulkersonAndCubicMatchingSystems.BfmStripPorts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Strip

variable {V E : Type}

abbrev New (E : Type) := E ⊕ Fin 10 ⊕ Bool

/-- The old edge names remain on the input side. The two new Boolean
edge names belong to the output side, in the order 7,2. -/
def block (a b : E) : Fin 8 → Star (New E) :=
  let n : Fin 10 → New E := fun i => .inr (.inl i)
  ![(.inl a,n 0,n 5), (n 0,n 1,n 7), (.inr (.inr true),n 1,n 8), (n 2,n 5,n 6),
    (n 2,n 8,n 9), (.inl b,n 3,n 6), (n 3,n 4,n 7), (.inr (.inr false),n 4,n 9)]

def paint (a b : E) (m : E → Bool) (t : Fin 10 → Bool) : New E → Bool
  | .inl e => m e
  | .inr (.inl i) => t i
  | .inr (.inr false) => m a
  | .inr (.inr true) => m b

theorem inside (a b : E) (m : E → Bool) (t : Fin 10 → Bool) (ht : tile (m a) (m b) t) :
    Perfect (block a b) (paint a b m t) := by
  intro i
  fin_cases i
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2.1
  · exact ht.2.2.2.2.1
  · exact ht.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2

def GoodFour (g : V → Star E) : Prop :=
  ∃ m : Fin 4 → E → Bool, (∀ i, Perfect g (m i)) ∧ ∀ e, between (fun i => m i e)

theorem goodCover {g : V → Star E} (h : GoodFour g) : Cover 4 g := by
  obtain ⟨m,hm,he⟩ := h
  refine ⟨m,hm,fun e => ?_⟩
  by_contra hn
  have ht (i : Fin 4) : m i e = false := Bool.eq_false_iff.mpr (fun t => hn ⟨i,t⟩)
  have hp := (he e).1
  simp [ht] at hp

theorem coverGood {G : Maz.Graph V E} (h : Cover 4 G.star) : GoodFour G.star := by
  obtain ⟨m,hm,he⟩ := h
  have hp := fourPositive he
  exact ⟨m,hm,fun e => ⟨hp e, fourRange (G := G) hm hp e⟩⟩

variable [DecidableEq E] [DecidableEq V]

def reroute (a b : E) (v w u : V) (e : E) : New E :=
  if e = a ∧ u = v then .inr (.inr false)
  else if e = b ∧ u = w then .inr (.inr true) else .inl e

/-- For independent edges a,b, v,w are the endpoints to move to the far side.
The algebraic lifting proof also works for arbitrary star systems. -/
def insert (g : V → Star E) (a b : E) (v w : V) : V ⊕ Fin 8 → Star (New E)
  | .inl u => maps (reroute a b v w u) (g u)
  | .inr i => block a b i

theorem saved (a b : E) (v w u : V) (m : E → Bool) (t : Fin 10 → Bool) (e : E) :
    paint a b m t (reroute a b v w u e) = m e := by
  unfold reroute
  split
  next h => rw [h.1]; rfl
  next =>
    split
    next h => rw [h.1]; rfl
    next => rfl

theorem extendPerfect {g : V → Star E} {m : E → Bool} (h : Perfect g m)
    (a b : E) (v w : V) (t : Fin 10 → Bool) (ht : tile (m a) (m b) t) :
    Perfect (insert g a b v w) (paint a b m t) := by
  rintro (u | i)
  · simpa only [One, insert, maps, saved] using h u
  · exact inside a b m t ht i

theorem insertBF {g : V → Star E} (h : BF g) (a b : E) (v w : V) :
    BF (insert g a b v w) := by
  obtain ⟨m,hm,ht⟩ := h
  obtain ⟨t,hi,he⟩ := lift6 (fun i => m i a) (fun i => m i b) (ht a) (ht b)
  refine ⟨fun i => paint a b (m i) (t i), fun i => extendPerfect (hm i) a b v w _ (hi i), ?_⟩
  rintro (e | i | (_ | _))
  · exact ht e
  · exact he i
  · exact ht a
  · exact ht b

theorem insertGood {g : V → Star E} (h : GoodFour g) (a b : E) (v w : V) :
    GoodFour (insert g a b v w) := by
  obtain ⟨m,hm,ht⟩ := h
  obtain ⟨t,hi,he⟩ := lift4 (fun i => m i a) (fun i => m i b) (ht a) (ht b)
  refine ⟨fun i => paint a b (m i) (t i), fun i => extendPerfect (hm i) a b v w _ (hi i), ?_⟩
  rintro (e | i | (_ | _))
  · exact ht e
  · exact he i
  · exact ht a
  · exact ht b

theorem insertCover {G : Maz.Graph V E} (h : Cover 4 G.star) (a b : E) (v w : V) :
    Cover 4 (insert G.star a b v w) := goodCover (insertGood (coverGood (G := G) h) a b v w)

end Strip

end Bfm
