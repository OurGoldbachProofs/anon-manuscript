import BergeFulkersonAndCubicMatchingSystems.BfmMazTriangle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Two vertex-disjoint edges may be deleted before contracting
vertices in a minimum counterexample. They cannot lie together in
a three-edge cut, so no bridge can appear. -/

variable {V W E : Type} {G : Graph V E} {b d : E}

def IndependentEdges (G : Graph V E) (b d : E) : Prop :=
  ∀ v, Inc G b v → Inc G d v → False

theorem IndependentEdges.ne (h : IndependentEdges G b d) : b ≠ d := by
  rintro rfl
  exact h (G.left _) (Or.inl rfl) (Or.inl rfl)

theorem IndependentEdges.two_each {f : V → Bool} (h : IndependentEdges G b d)
    (hb : Cross G f b) (hd : Cross G f d) (t : Bool) :
    ∃ u v, f u ≠ t ∧ f v ≠ t ∧ u ≠ v := by
  obtain ⟨u,hu,hi⟩ := hb.endpoint (!t)
  obtain ⟨v,hv,hj⟩ := hd.endpoint (!t)
  exact ⟨u,v,by rw [hu]; simp, by rw [hv]; simp, fun he => h u hi (he.symm ▸ hj)⟩

theorem Minimal.delete_independent [Fintype V] [Finite E] (h : Minimal G)
    (hi : IndependentEdges G b d) (f : V → Bool) (e : E) (heb : e ≠ b) (hed : e ≠ d)
    (hc : ∀ k, Cross G f k → k = e ∨ k = b ∨ k = d) : ¬ Cross G f e := by
  intro he
  by_cases hb : Cross G f b
  · by_cases hd : Cross G f d
    · exact h.no_three (show ThreeCut G f (e,b,d) from
        ⟨⟨heb,hed,hi.ne⟩,fun k => ⟨hc k,by rintro (rfl | rfl | rfl) <;> assumption⟩⟩)
        (hi.two_each hb hd)
    · exact h.no_two (show TwoCut G f e b from ⟨heb,fun k => by have := hc k; grind⟩)
  by_cases hd : Cross G f d
  · exact h.no_two (show TwoCut G f e d from ⟨hed,fun k => by have := hc k; grind⟩)
  exact no_single h.bridgeless f e (fun k => by have := hc k; grind)

def Kept (G : Graph V E) (q : V → W) (b d k : E) : Prop :=
  Survives G q k ∧ k ≠ b ∧ k ≠ d

structure Splice (G : Graph V E) (q : V → W) (b d : E) (s : W → E × E × E) : Prop where
  triple : ∀ w, distinct (s w)
  localEdges : ∀ w e, occurs e (s w) ↔ Touch G q w e ∧ e ≠ b ∧ e ≠ d

variable {q : V → W} {s : W → E × E × E}

theorem Splice.kept (H : Splice G q b d s) (w : W) (k : E) (hk : occurs k (s w)) :
    Kept G q b d k := by
  have h := (H.localEdges w k).mp hk
  exact ⟨h.1.1,h.2⟩

def Splice.graph (H : Splice G q b d s) : Graph W {e // Kept G q b d e} where
  left e := q (G.left e.val)
  right e := q (G.right e.val)
  star w := restrictStar (Kept G q b d) (s w) (H.kept w)
  proper e := e.property.1
  distinctAt w := by
    have h := H.triple w
    exact ⟨fun he => h.1 (congrArg Subtype.val he),
      fun he => h.2.1 (congrArg Subtype.val he), fun he => h.2.2 (congrArg Subtype.val he)⟩
  incident w e := by
    have he := H.localEdges w e.val
    rw [and_iff_left e.property.2, Touch, and_iff_right e.property.1] at he
    simp only [occurs, restrictStar, ← Subtype.val_inj]
    exact he

variable [Fintype V] [Finite E]

theorem Splice.bridgeless (H : Splice G q b d s) (h : Minimal G)
    (hi : IndependentEdges G b d) : Bridgeless H.graph := by
  intro e f hc
  apply not_not.mp
  apply h.delete_independent hi (fun v => f (q v)) e.val e.property.2.1 e.property.2.2
  intro k hk
  by_cases hb : k = b
  · exact Or.inr (Or.inl hb)
  by_cases hd : k = d
  · exact Or.inr (Or.inr hd)
  have hs : Kept G q b d k := ⟨fun he => hk (congrArg f he),hb,hd⟩
  left
  by_contra hn
  exact hk (hc ⟨k,hs⟩ (fun he => hn (congrArg Subtype.val he)))

theorem Minimal.splice [Fintype W] (h : Minimal G) (hi : IndependentEdges G b d)
    (H : Splice G q b d s) (hsize : Fintype.card W < Fintype.card V) :
    ∃ m, Double m ∧ ∀ i w, degree (m i) (s w) = 1 := by
  classical
  obtain ⟨m,hm,hc⟩ := h.smaller H.graph hsize (H.bridgeless h hi)
  let x := fun i e => if hs : Kept G q b d e then m i ⟨e,hs⟩ else if i.val < 2 then 1 else 0
  have hx : ∀ i e (he : Kept G q b d e), x i e = m i ⟨e,he⟩ :=
    fun i e he => dite_eq_left he
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases he : Kept G q b d e
    · simp only [six, fun i => hx i e he]
      exact hc ⟨e,he⟩
    · simp only [six, x, he, ↓reduceDIte]
      decide
  · intro i w
    unfold degree
    rw [hx _ _ (H.kept w _ (Or.inl rfl)), hx _ _ (H.kept w _ (Or.inr (Or.inl rfl))),
      hx _ _ (H.kept w _ (Or.inr (Or.inr rfl)))]
    exact hm i w

end Bfm.Maz
