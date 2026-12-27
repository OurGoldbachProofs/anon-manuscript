import TutteFlowBoundaryPotentialSystems.TfbExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Packing

variable {V E I : Type} {n : ℕ}

theorem count_crossings [Fintype E] [DecidableEq V] [DecidableEq I]
    (G : Network V E) (p : V → I) :
    crossings (fun e => {G.src e, G.tgt e}) p =
      (Finset.univ.filter (fun e => p (G.src e) ≠ p (G.tgt e))).card := by
  classical
  unfold crossings
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩ eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ne (by simp [eq])
  · intro ne
    exact ⟨G.src e, by simp, G.tgt e, by simp, ne⟩

theorem packing_lower [Fintype I] [Nonempty V] (p : V → I) (hp : Function.Surjective p)
    (G : Network V E) (F K : Fin n → Finset E)
    (conn : ∀ i, Spans G (F i))
    (cover : ∀ i, ∀ e ∈ F i, p (G.src e) ≠ p (G.tgt e) → e ∈ K i) :
    n * (Fintype.card I - 1) ≤ ∑ i, (K i).card := by
  have hi (i : Fin n) : Fintype.card I - 1 ≤ (K i).card := by
    have := spanning_lower G (F i) (K i) (conn i) p hp (cover i)
    omega
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

theorem packing_tight [Fintype I] [Nonempty I] (K : Fin n → Finset E)
    (lower : n * (Fintype.card I - 1) ≤ ∑ i, (K i).card)
    (upper : ∀ i, (K i).card + 1 ≤ Fintype.card I) :
    ∀ i, (K i).card + 1 = Fintype.card I := by
  have pos : 0 < Fintype.card I := Fintype.card_pos
  intro j
  by_contra bad
  have lt : (∑ i, (K i).card) < ∑ _i : Fin n, (Fintype.card I - 1) := by
    apply Finset.sum_lt_sum
    · intro i _
      have := upper i
      omega
    · exact ⟨j, Finset.mem_univ _, by have := upper j; omega⟩
  simp at lt
  exact lt.not_ge lower

variable [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E]

theorem pack_implies_bound (G : Network V E) (h : TreePack G.src G.tgt n) :
    PartitionBound (fun e => {G.src e, G.tgt e}) n := by
  classical
  obtain ⟨F,dis,trees⟩ := h
  intro I _ p hp
  let K := fun i => (F i).filter (fun e => p (G.src e) ≠ p (G.tgt e))
  have disjoint : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint K := by
    intro i _ j _ ne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (dis i j ne)
  rw [count_crossings]
  refine (packing_lower p hp G F K (fun i => (trees i).2)
    (fun i e he c => Finset.mem_filter.mpr ⟨he,c⟩)).trans ?_
  rw [← Finset.card_biUnion disjoint]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem bound_implies_pack (G : Network V E)
    (h : PartitionBound (fun e => {G.src e, G.tgt e}) n) : TreePack G.src G.tgt n := by
  classical
  obtain ⟨F,best⟩ := best_exists G n
  obtain ⟨I,inst,p,hp,internal,factor⟩ := movable_partition G F
  let K := fun i => (F i).filter (fun e => p (G.src e) ≠ p (G.tgt e))
  have bounds (i : Fin n) := colour_bound p hp internal factor best i (K i)
    (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2)
  have lower : n * (Fintype.card I - 1) ≤ ∑ i, (K i).card := by
    apply (h I p hp).trans
    rw [count_crossings]
    apply le_trans _ (Finset.card_biUnion_le (s := Finset.univ) (t := K))
    apply Finset.card_le_card
    intro e he
    have cross := (Finset.mem_filter.mp he).2
    have used : ∃ i, e ∈ F i := by
      by_contra! free
      exact cross (internal e ⟨F, .start best, free⟩)
    obtain ⟨i,hi⟩ := used
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi,cross⟩⟩
  have : Nonempty I := Nonempty.map p ‹Nonempty V›
  have tight := packing_tight (I := I) K lower (fun i => (bounds i).1)
  refine ⟨F, best.1.1, fun i => ?_⟩
  have conn := (bounds i).2 (tight i)
  exact ⟨tree_size G (F i) (best.1.2 i) conn, conn⟩

end Packing

/-- Nash-Williams–Tutte for finite multigraphs, with loops allowed. -/
theorem nash_williams_tutte {V E : Type} [Nonempty V] [Fintype V] [DecidableEq V]
    [Fintype E] (s t : E → V) (n : ℕ) :
    PartitionBound (fun e => {s e, t e}) n ↔ TreePack s t n :=
  ⟨Packing.bound_implies_pack ⟨s,t⟩, Packing.pack_implies_bound ⟨s,t⟩⟩

end Tfb
