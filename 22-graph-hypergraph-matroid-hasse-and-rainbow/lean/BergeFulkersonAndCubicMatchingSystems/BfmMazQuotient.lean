import Mathlib.Data.Fintype.Option
import BergeFulkersonAndCubicMatchingSystems.BfmMazAlign
import BergeFulkersonAndCubicMatchingSystems.BfmMazExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Cut quotients. Identify vertices, discard loops, and keep all other
edge identifiers. A singleton cut of a quotient lifts to a singleton
cut of the original graph. -/

variable {V E W : Type} (G : Graph V E)

def Survives (q : V → W) (e : E) : Prop := q (G.left e) ≠ q (G.right e)

def Touch (q : V → W) (w : W) (e : E) : Prop :=
  Survives G q e ∧ (q (G.left e) = w ∨ q (G.right e) = w)

structure CubicMap (q : V → W) (s : W → E × E × E) : Prop where
  triple : ∀ w, distinct (s w)
  localEdges : ∀ w e, occurs e (s w) ↔ Touch G q w e

def restrictStar (p : E → Prop) (s : E × E × E) (h : ∀ e, occurs e s → p e) :
    {e // p e} × {e // p e} × {e // p e} :=
  (⟨s.1, h _ (Or.inl rfl)⟩, ⟨s.2.1, h _ (Or.inr (Or.inl rfl))⟩,
    ⟨s.2.2, h _ (Or.inr (Or.inr rfl))⟩)

variable {G} {q : V → W} {s : W → E × E × E}

def CubicMap.graph (H : CubicMap G q s) : Graph W {e // Survives G q e} where
  left e := q (G.left e.val)
  right e := q (G.right e.val)
  star w := restrictStar (Survives G q) (s w) (fun e h => ((H.localEdges w e).mp h).1)
  proper e := e.property
  distinctAt w := by
    have h := H.triple w
    exact ⟨fun he => h.1 (congrArg Subtype.val he),
      fun he => h.2.1 (congrArg Subtype.val he), fun he => h.2.2 (congrArg Subtype.val he)⟩
  incident w e := by
    have he := H.localEdges w e.val
    simp only [Touch, e.property, true_and] at he
    simp only [occurs, restrictStar, ← Subtype.val_inj]
    exact he

theorem CubicMap.bridgeless (H : CubicMap G q s) (hb : Bridgeless G) :
    Bridgeless H.graph := by
  intro e f h
  apply hb e.val (fun v => f (q v))
  intro k hk
  by_cases hsurv : Survives G q k
  · exact h ⟨k,hsurv⟩ (fun he => hk (congrArg Subtype.val he))
  · have ht : q (G.left k) = q (G.right k) := not_not.mp hsurv
    exact congrArg f ht

/-- Minimality uses the number of vertices, and quantifies over
all finite bridgeless loopless cubic multigraphs. -/
structure Minimal (G : Graph V E) [Fintype V] [Finite E] : Prop where
  bridgeless : Bridgeless G
  fails : ¬ BF G
  smaller : ∀ {X Y : Type} [Fintype X] [Finite Y] (H : Graph X Y),
    Fintype.card X < Fintype.card V → Bridgeless H → BF H

/-- Rows can be extended to deleted edge names arbitrarily, subject
only to multiplicity two. This makes the gluing step total. -/
theorem Minimal.quotient [Fintype V] [Finite E] [Fintype W] (h : Minimal G)
    (H : CubicMap G q s) (hsize : Fintype.card W < Fintype.card V) :
    ∃ m, Double m ∧ ∀ i w, degree (m i) (s w) = 1 := by
  classical
  obtain ⟨m,hm,hc⟩ := h.smaller H.graph hsize (H.bridgeless h.bridgeless)
  let x := fun i e => if hs : Survives G q e then m i ⟨e,hs⟩ else if i.val < 2 then 1 else 0
  have hx : ∀ i e (he : Survives G q e), x i e = m i ⟨e,he⟩ :=
    fun i e he => dite_eq_left he
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases he : Survives G q e
    · simp only [six, fun i => hx i e he]
      exact hc ⟨e,he⟩
    · simp only [six, x, he, ↓reduceDIte]
      decide
  · intro i w
    have hs : ∀ e, occurs e (s w) → Survives G q e :=
      fun e he => ((H.localEdges w e).mp he).1
    unfold degree
    rw [hx _ _ (hs _ (Or.inl rfl)), hx _ _ (hs _ (Or.inr (Or.inl rfl))),
      hx _ _ (hs _ (Or.inr (Or.inr rfl)))]
    exact hm i w

/-- Keeping one side and one extra vertex is a strict reduction as
soon as two distinct vertices lie on the other side. -/
theorem side_smaller [Fintype V] (f : V → Bool) (t : Bool)
    (h : ∃ u v, f u ≠ t ∧ f v ≠ t ∧ u ≠ v) :
    Fintype.card (Option {v // f v = t}) < Fintype.card V := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  let g : Option {v // f v = t} → V := fun z => z.elim a Subtype.val
  apply Fintype.card_lt_of_injective_not_surjective g
  · rintro (_ | ⟨u,hu⟩) (_ | ⟨v,hv⟩) he
    · rfl
    · change a = v at he
      exact (ha (he.symm ▸ hv)).elim
    · change u = a at he
      exact (ha (he ▸ hu)).elim
    · exact congrArg some (Subtype.ext he)
  · intro hs
    obtain ⟨(_ | ⟨u,hu⟩),he⟩ := hs b
    · exact hab he
    · change u = b at he
      exact hb (he ▸ hu)

end Bfm.Maz
