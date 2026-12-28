import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeBranch
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeImprove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- The missing vertex's own degree cannot serve as a replacement for a lost neighbour.
theorem treeCardSeparation (hn : 3 ≤ Fintype.card V) (c : V)
    (hs : ∀ x y, G.Adj c x → y ≠ c → ¬G.Adj c y → valence G x ≠ valence G y + 1) :
    VertexReconstructible G := by
  intro H h
  obtain ⟨q,hq⟩ := h
  have hd : SameVDeck G H := ⟨q,hq⟩
  obtain ⟨p,_,hp⟩ := hq c
  refine treeJoinCenter (sameMass hn hd) hp ?_
  intro a ha
  by_contra he
  obtain ⟨b,hb₁,hb₂,_,hb₃⟩ := treeDegree_exchange hn hd hp ha he
  exact hs _ _ ha (fun e => hb₁.ne (congrArg p e.symm)) hb₂ hb₃.symm

theorem treeDegreeOutlier (hn : 3 ≤ Fintype.card V) (c : V)
    (hs : ∀ x y, x ≠ c → y ≠ c → valence G x ≠ valence G y + 1) :
    VertexReconstructible G :=
  treeCardSeparation hn c (fun x y hx hy _ => hs x y hx.ne.symm hy)

-- One exceptional degree, of arbitrary size, suffices. No tree assumption is used.
theorem treeAlmostRegular (hn : 3 ≤ Fintype.card V)
    (d : ℕ) (c : V) (hr : ∀ v, v ≠ c → valence G v = d) : VertexReconstructible G := by
  apply treeDegreeOutlier hn c
  intro x y hx hy
  rw [hr x hx, hr y hy]
  omega

theorem treeTwoDegreesOffRoot (hn : 3 ≤ Fintype.card V) (c : V)
    {d e : ℕ} (hd : d + 1 < e)
    (hr : ∀ v, v ≠ c → valence G v = d ∨ valence G v = e) : VertexReconstructible G := by
  apply treeDegreeOutlier hn c
  intro x y hx hy
  have h := hr x hx
  have k := hr y hy
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- If deleting x leaves a single exceptional degree, ambiguity forces its exact value
-- and dictates which side of the missing neighbourhood it must lie on.
theorem treeOutlier_ambiguity (hn : 3 ≤ Fintype.card V) (hf : ¬VertexReconstructible G)
    (x y : V) (d : ℕ) (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d) :
    (G.Adj x y ∧ valence G y = d + 1) ∨ (¬G.Adj x y ∧ d = valence G y + 1) := by
  have h : ¬∀ a b, G.Adj x a → b ≠ x → ¬G.Adj x b → valence G a ≠ valence G b + 1 :=
    fun hs => hf (treeCardSeparation hn x hs)
  push Not at h
  obtain ⟨a,b,ha,hb,hc,he⟩ := h
  by_cases hya : a = y
  · subst a
    have hne : b ≠ y := fun e => hc (e.symm ▸ ha)
    exact Or.inl ⟨ha, by rwa [hr _ hb hne] at he⟩
  rw [hr _ ha.ne.symm hya] at he
  by_cases hyb : b = y
  · subst b
    exact Or.inr ⟨hc,he⟩
  rw [hr _ hb hyb] at he
  omega

theorem treeTwoOutliers (hn : 3 ≤ Fintype.card V) (x y : V) (d : ℕ)
    (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d) (hd : valence G x ≠ valence G y) :
    VertexReconstructible G := by
  by_contra hf
  have h₁ := treeOutlier_ambiguity hn hf x y d hr
  have h₂ := treeOutlier_ambiguity hn hf y x d (fun v hy hx => hr v hx hy)
  rw [G.adj_comm y x] at h₂
  rcases h₁ with ⟨ha,he⟩ | ⟨ha,he⟩ <;> rcases h₂ with ⟨hb,hg⟩ | ⟨hb,hg⟩ <;> first
    | contradiction
    | omega

-- In particular this applies to a cycle bearing a single nonempty pendant path.
theorem treeOneLeafOneFork (hn : 3 ≤ Fintype.card V) {x y : V}
    (hx : valence G x = 1) (hy : valence G y = 3)
    (hr : ∀ v, v ≠ x → v ≠ y → valence G v = 2) : VertexReconstructible G :=
  treeTwoOutliers hn x y 2 hr (by omega)

end GraphReconstructionDeckAndAlgebraicSystems
