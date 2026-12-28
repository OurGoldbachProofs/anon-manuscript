import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeMirror
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- One reversal repairs a missing spoke while preserving all previous agreements.
theorem treeImproveLocal (ht : G.IsTree) (hc : H.Connected) (hp : TreeCardMap G H c p)
    (hg : ∀ v, v ≠ c → (treeCut G c).Reachable a v → valence G v ≤ 2)
    (hh : ∀ v, v ≠ c → (treeCut G c).Reachable a v → H.Adj (p c) (p v) → valence H (p v) ≤ 2)
    (ha : G.Adj c a) (hn : ¬H.Adj (p c) (p a)) :
    ∃ q : Equiv.Perm V, q c = p c ∧ TreeCardMap G H c q ∧ H.Adj (q c) (q a) ∧
      ∀ b, G.Adj c b → H.Adj (p c) (p b) → H.Adj (q c) (q b) := by
  obtain ⟨n,f,hpos,rfl,hb,hne,hinj,hadj⟩ := treeFindLeg hc hp ha hn
  obtain ⟨r,hr,hx,hi⟩ := treeMirror hinj
  have hz := hx _ hne
  have e := treeCut_leg hne hadj
  refine ⟨r.trans p, congrArg p hz, treeMirror_card hp hr hx hi hz hadj
    (treeLeg_neighbors hp (fun i w => hg _ (hne i w) (e i w))
      (hh _ (hne 0 (Nat.zero_le _)) (e 0 (Nat.zero_le _)) hb) hpos ha hb hne hinj hadj), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hz, hr _ le_rfl, Nat.sub_self]
    exact hb
  · intro b he he'
    have hn' (i) (h : i ≤ n) : f i ≠ b := by
      rintro rfl
      have e := treeLeg_unique ht.isAcyclic ha hne hinj hadj i h he
      exact hn (e ▸ he')
    rw [Equiv.trans_apply, Equiv.trans_apply, hz, hx _ hn']
    exact he'

theorem treeImprove (ht : G.IsTree) (hc : H.Connected) (hp : TreeCardMap G H c p)
    (hg : ∀ v, v ≠ c → valence G v ≤ 2)
    (hh : ∀ v, v ≠ p c → valence H v ≤ 2)
    (ha : G.Adj c a) (hn : ¬H.Adj (p c) (p a)) :
    ∃ q : Equiv.Perm V, q c = p c ∧ TreeCardMap G H c q ∧ H.Adj (q c) (q a) ∧
      ∀ b, G.Adj c b → H.Adj (p c) (p b) → H.Adj (q c) (q b) :=
  treeImproveLocal ht hc hp (fun v hv _ => hg v hv)
    (fun _ hv _ _ => hh _ (p.injective.ne hv)) ha hn

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treeOptimizeCard (h : CardIso G H c a) :
    ∃ p : Equiv.Perm V, p c = a ∧ TreeCardMap G H c p ∧
      ∀ q : Equiv.Perm V, q c = a → TreeCardMap G H c q →
      (∀ b, G.Adj c b → H.Adj a (p b) → H.Adj a (q b)) →
      ∀ b, G.Adj c b → H.Adj a (q b) → H.Adj a (p b) := by
  classical
  let U := Finset.univ.filter (fun p : Equiv.Perm V => p c = a ∧ TreeCardMap G H c p)
  let B (p : Equiv.Perm V) := Finset.univ.filter (fun b => G.Adj c b ∧ H.Adj a (p b))
  have hu : U.Nonempty := by
    obtain ⟨p,h₁,h₂⟩ := h
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image U (fun p => (B p).card) hu
  obtain ⟨hp₁,hp₂⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p,hp₁,hp₂,?_⟩
  intro q hq₁ hq₂ hle b hb he
  have hsub : B p ⊆ B q := by
    intro x hx
    obtain ⟨hu',hx',h₁⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hu',hx',hle x hx' h₁⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq₁,hq₂⟩))
  have hm : b ∈ B q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,he⟩
  rw [← heq] at hm
  exact (Finset.mem_filter.mp hm).2.2

theorem treeJoinCenter (hm : dartMass G = dartMass H) (hp : TreeCardMap G H c p)
    (he : ∀ a, G.Adj c a → H.Adj (p c) (p a)) : Nonempty (G ≃g H) := by
  apply fullFromInclusion p hm
  intro x y h
  by_cases hx : x = c
  · subst x
    exact he _ h
  by_cases hy : y = c
  · subst y
    exact (he _ h.symm).symm
  exact (hp _ _ hx hy).mp h

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- Every subdivision of a star, allowing the centre to have degree one or two.
theorem treeSpider (hn : 3 ≤ Fintype.card V) (ht : G.IsTree) (c : V)
    (hg : ∀ v, v ≠ c → valence G v ≤ 2) : VertexReconstructible G := by
  intro H h
  obtain ⟨q,hq⟩ := h
  have hd : SameVDeck G H := ⟨q,hq⟩
  have hc := (connectedRecognizable hn hd).mp ht.connected
  obtain ⟨p,hpc,hp,hmax⟩ := treeOptimizeCard (hq c)
  have hh (v) (h : v ≠ p c) : valence H v ≤ 2 := by
    obtain ⟨x,rfl⟩ := q.surjective v
    rw [← deletedDegree hn hd (hq x)]
    exact hg _ (fun e => h (by rw [e,hpc]))
  refine treeJoinCenter (sameMass hn hd) hp ?_
  intro a ha
  by_contra he
  obtain ⟨r,hrc,hr,hra,hrb⟩ := treeImprove ht hc hp hg hh ha he
  rw [hrc] at hra hrb
  rw [← hpc] at hmax
  exact he (hmax r hrc hr hrb a ha hra)

theorem treeSingleFork (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hu : ∀ v w, 3 ≤ valence G v → 3 ≤ valence G w → v = w) :
    VertexReconstructible G := by
  by_cases h : ∃ v, 3 ≤ valence G v
  · obtain ⟨v,hv⟩ := h
    exact treeSpider hn ht v fun x hx => Nat.le_of_not_gt fun e => hx (hu _ _ e hv)
  · push Not at h
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact treeSpider hn ht v fun x _ => Nat.le_of_lt_succ (h x)

theorem treePath (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (h : ∀ x, valence G x ≤ 2) : VertexReconstructible G :=
  treeSingleFork hn ht (fun v _ hv _ => ((h v).not_gt hv).elim)

end GraphReconstructionDeckAndAlgebraicSystems
