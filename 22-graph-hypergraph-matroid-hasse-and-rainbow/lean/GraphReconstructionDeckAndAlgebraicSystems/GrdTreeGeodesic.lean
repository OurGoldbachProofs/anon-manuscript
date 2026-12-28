import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

theorem treeWalk_avoids {x y : V} (w : G.Walk x y) (hn : c ∉ w.support) :
    (treeCut G c).Reachable x y := by
  induction w with
  | nil => exact .rfl
  | @cons x y z e w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hn
    have ht := (not_or.mp hn).2
    have he : (treeCut G c).Adj x y :=
      ⟨Ne.symm (not_or.mp hn).1, fun h => ht (h ▸ w.start_mem_support),e⟩
    exact he.reachable.trans (ih ht)

theorem treeDistance_split (h : G.Connected) {x y : V}
    (hn : ¬(treeCut G c).Reachable x y) :
    G.dist x y = G.dist x c + G.dist c y := by
  obtain ⟨w,hw,he⟩ := (h x y).exists_path_of_dist
  have hm : c ∈ w.support := by
    by_contra h'
    exact hn (treeWalk_avoids w h')
  obtain ⟨u,v,_,_,hu⟩ := hw.mem_support_iff_exists_append.mp hm
  rw [hu,SimpleGraph.Walk.length_append] at he
  exact le_antisymm h.dist_triangle ((Nat.add_le_add (SimpleGraph.dist_le u)
    (SimpleGraph.dist_le v)).trans_eq he)

theorem treeDistance_first (h : G.Connected) {x : V} (hx : x ≠ c) :
    ∃ a, G.Adj c a ∧ (treeCut G c).Reachable a x ∧ G.dist a x < G.dist c x := by
  obtain ⟨w,hw,he⟩ := (h c x).exists_path_of_dist
  cases w with
  | nil => exact (hx rfl).elim
  | cons e w =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    rw [SimpleGraph.Walk.length_cons] at he
    exact ⟨_,e,treeWalk_avoids w hw.2, (Nat.lt_succ_of_le (SimpleGraph.dist_le w)).trans_eq he⟩

theorem treeDistance_toward (ht : G.IsTree) (ha : G.Adj c a) {x : V} (hx : x ≠ c)
    (hr : (treeCut G c).Reachable a x) : G.dist a x < G.dist c x := by
  obtain ⟨b,hb,hbr,hbl⟩ := treeDistance_first ht.connected hx
  have he := treeCut_unique ht ha hb (hr.trans hbr.symm)
  exact he.symm ▸ hbl

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- A vertex minimizing eccentricity has two nearly opposite longest arms.
theorem treeCenter (ht : G.IsTree) (k : ℕ) (hd : ∀ x y, G.dist x y ≤ 2 * k) :
    ∃ c, ∀ x, G.dist c x ≤ k := by
  classical
  have : Nonempty V := ht.connected.nonempty
  let E (x : V) := Finset.univ.sup (G.dist x)
  have bound (x y : V) : G.dist x y ≤ E x := Finset.le_sup (Finset.mem_univ _)
  obtain ⟨c,_,hmin⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  refine ⟨c, ?_⟩
  intro x
  by_contra! he
  have hx : x ≠ c := by
    intro e
    rw [e,SimpleGraph.dist_self] at he
    omega
  obtain ⟨a,ha,hra,_⟩ := treeDistance_first ht.connected hx
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (G.dist a) Finset.univ_nonempty
  have hm : E c ≤ G.dist a y := (hmin a (Finset.mem_univ _)).trans (Finset.sup_le hy)
  have hx' := bound c x
  have hy' := bound c y
  have hoc := SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm
  have k₀ : 0 < k := by
    have := hd a c
    omega
  have hyc : y ≠ c := by
    intro e
    rw [e,hoc] at hm
    omega
  have hn : ¬(treeCut G c).Reachable x y := by
    intro hxy
    have := treeDistance_toward ht ha hyc (hra.trans hxy)
    omega
  have hdist := treeDistance_split ht.connected hn
  rw [SimpleGraph.dist_comm (u := x) (v := c)] at hdist
  have htri := ht.connected.dist_triangle (u := a) (v := c) (w := y)
  have := hd x y
  omega

end GraphReconstructionDeckAndAlgebraicSystems
