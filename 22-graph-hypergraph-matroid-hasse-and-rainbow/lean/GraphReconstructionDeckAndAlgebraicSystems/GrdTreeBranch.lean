import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeLeg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable {n : ℕ} {f : ℕ → V}

-- Retain the deleted point as an isolated placeholder.
def treeCut (G : SimpleGraph V) (c : V) : SimpleGraph V where
  Adj x y := x ≠ c ∧ y ≠ c ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem treeCut_move (hp : TreeCardMap G H c p) {x y : V}
    (hr : (treeCut G c).Reachable x y) : (treeCut H (p c)).Reachable (p x) (p y) := by
  let g : treeCut G c →g treeCut H (p c) :=
    ⟨p, fun {_ _} he => ⟨p.injective.ne he.1, p.injective.ne he.2.1,
      (hp _ _ he.1 he.2.1).mp he.2.2⟩⟩
  exact hr.map g

theorem treeCut_unique (ht : G.IsTree) {x y : V} (hx : G.Adj c x) (hy : G.Adj c y)
    (hr : (treeCut G c).Reachable x y) : x = y := by
  by_contra hn
  have hs : treeCut G c ≤ G.deleteEdges {s(c,y)} := by
    intro v w h
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨h.2.2, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    exact not_or.mpr ⟨fun e => h.1 e.1,fun e => h.2.1 e.2⟩
  have he : (G.deleteEdges {s(c,y)}).Adj c x := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.congr_right]
    exact ⟨hx, hn⟩
  exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    ht.isAcyclic hy) (he.reachable.trans (hr.mono hs))

theorem treeCut_leg (hne : ∀ i ≤ n, f i ≠ c)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))) (i : ℕ) (hi : i ≤ n) :
    (treeCut G c).Reachable (f n) (f i) := by
  induction hi using Nat.decreasingInduction with
  | self => exact .rfl
  | of_succ i hi ih =>
    exact ih.trans (SimpleGraph.Adj.reachable
      (show (treeCut G c).Adj (f (i+1)) (f i) from ⟨hne _ hi,hne _ hi.le,(hadj i hi).symm⟩))

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treeCard_balance (hp : TreeCardMap G H c p)
    (hv : valence G c = valence H (p c)) (x : V) :
    valence G x + link H (p c) (p x) = valence H (p x) + link G c x := by
  classical
  by_cases e : x = c
  · subst x
    simp [hv,link_self]
  have h := valence_restore G c x
  rw [residual_paired p c x e hp, link_flip G x c] at h
  have f := valence_restore H (p c) (p x)
  rw [link_flip H] at f
  omega

theorem treeDegree_exchange (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H)
    (hp : TreeCardMap G H c p) (ha : G.Adj c a) (hm : ¬H.Adj (p c) (p a)) :
    ∃ b, H.Adj (p c) (p b) ∧ ¬G.Adj c b ∧ valence H (p b) = valence G a ∧
      valence G b + 1 = valence G a := by
  classical
  have hv := deletedDegree hn h (show CardIso G H c (p c) from ⟨p,rfl,hp⟩)
  let U := Finset.univ.filter (fun x => valence G a ≤ valence G x)
  let W := Finset.univ.filter (fun x => valence G a ≤ valence H (p x))
  have heq : U.card = W.card := by
    obtain ⟨q,hq⟩ := (labelMultiset _ _).mp (degreeSequence hn h)
    unfold U W
    rw [Finset.card_filter, Finset.card_filter]
    conv_lhs => arg 2; ext x; rw [hq x]
    exact (Equiv.sum_comp q (fun x => if valence G a ≤ valence H x then 1 else 0)).trans
      (Equiv.sum_comp p (fun x => if valence G a ≤ valence H x then 1 else 0)).symm
  have ha' := treeCard_balance hp hv a
  rw [(link_one _ _ _).mpr ha] at ha'
  have hn' : link H (p c) (p a) ≠ 1 := mt (link_one _ _ _).mp hm
  have hs : ¬W ⊆ U := by
    intro he
    have eq := Finset.eq_of_subset_of_card_le he heq.le
    have hm' : a ∈ W := eq.symm ▸ (show a ∈ U by simp [U])
    have hle := link_le_one H (p c) (p a)
    have := (Finset.mem_filter.mp hm').2
    omega
  obtain ⟨b,hb₁,hb₂⟩ := Finset.not_subset.mp hs
  have hb := treeCard_balance hp hv b
  have hg := link_le_one G c b
  have hh := link_le_one H (p c) (p b)
  have hw : valence G a ≤ valence H (p b) := (Finset.mem_filter.mp hb₁).2
  have hu : ¬valence G a ≤ valence G b := fun e => hb₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  refine ⟨b, ?_⟩
  rw [← link_one, ← link_one]
  exact ⟨by omega,by omega,by omega,by omega⟩

end GraphReconstructionDeckAndAlgebraicSystems
