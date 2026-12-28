import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeForkCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {x y a : V}

theorem treeMetricPath (ht : G.IsTree) {w : G.Walk x y} (hw : w.IsPath) :
    w.length = G.dist x y := by
  obtain ⟨v,hv,he⟩ := (ht.connected x y).exists_path_of_dist
  rwa [(ht.existsUnique_path x y).unique hw hv]

theorem treeMetricZero (ht : G.IsTree) (x y : V) : G.dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨v,_,he⟩ := (ht.connected x y).exists_path_of_dist
    have e := v.getVert_length
    rwa [he,h,v.getVert_zero] at e
  · rintro rfl
    exact SimpleGraph.dist_self

theorem treeMetricStep (ht : G.IsTree) (ha : G.Adj x a)
    (hy : y ≠ x) (hr : (treeCut G x).Reachable a y) :
    G.dist x y = G.dist a y + 1 := by
  have := treeDistance_toward ht ha hy hr
  have hm := ht.dist_eq_dist_add_one_of_adj y ha
  rw [SimpleGraph.dist_comm (u := y), SimpleGraph.dist_comm (u := y)] at hm
  omega

variable [Fintype V]

theorem treeLeafUnique (hv : valence G x = 1) (ha : G.Adj x a) (hy : G.Adj x y) :
    a = y := by
  classical
  rw [valence_degree, ← SimpleGraph.card_neighborFinset_eq_degree] at hv
  exact Finset.card_le_one.mp hv.le a ((G.mem_neighborFinset _ _).mpr ha)
    y ((G.mem_neighborFinset _ _).mpr hy)

theorem treeLeafStep (ht : G.IsTree) (hv : valence G x = 1)
    (ha : G.Adj x a) (hy : y ≠ x) : G.dist x y = G.dist a y + 1 := by
  obtain ⟨b,hb,hr,_⟩ := treeDistance_first ht.connected hy
  exact treeMetricStep ht ha hy ((treeLeafUnique hv ha hb).symm ▸ hr)

theorem treeLeafReach (ht : G.IsTree) (hv : valence G a = 1) (hx : x ≠ a)
    (hy : y ≠ a) : (treeCut G a).Reachable x y := by
  obtain ⟨b,hb,hr,_⟩ := treeDistance_first ht.connected hx
  obtain ⟨c,hc,hs,_⟩ := treeDistance_first ht.connected hy
  obtain rfl := treeLeafUnique hv hb hc
  exact hr.symm.trans hs

theorem treeLeafAvoid (ht : G.IsTree) (hv : valence G a = 1)
    (hx : x ≠ a) (hy : y ≠ a) {w : G.Walk x y} (hw : w.IsPath) : a ∉ w.support := by
  intro hm
  obtain ⟨u,v,hu,hv',rfl⟩ := hw.mem_support_iff_exists_append.mp hm
  have he := treeMetricPath ht hw
  rw [SimpleGraph.Walk.length_append, treeMetricPath ht hu, treeMetricPath ht hv',
    SimpleGraph.dist_comm (u := x) (v := a)] at he
  obtain ⟨b,hb,_⟩ := treeDistance_first ht.connected hx
  rw [treeLeafStep ht hv hb hx,treeLeafStep ht hv hb hy] at he
  have e := ht.connected.dist_triangle (u := x) (v := b) (w := y)
  rw [SimpleGraph.dist_comm (u := x) (v := b)] at e
  omega

theorem treeMetricCard (ht : G.IsTree) (hu : H.IsTree) (hv : valence G a = 1)
    {p : Equiv.Perm V} (hp : TreeCardMap G H a p) (hx : x ≠ a) (hy : y ≠ a) :
    G.dist x y = H.dist (p x) (p y) := by
  obtain ⟨w,hw⟩ := (treeLeafReach ht hv hx hy).exists_isPath
  let f : treeCut G a →g G := ⟨id, fun {_ _} h => h.2.2⟩
  let g : treeCut G a →g H := ⟨p, fun {_ _} h => (hp _ _ h.1 h.2.1).mp h.2.2⟩
  have eg : w.length = G.dist x y := by
    simpa only [SimpleGraph.Walk.length_map] using! treeMetricPath ht
      (SimpleGraph.Walk.IsPath.map (f := f) Function.injective_id hw)
  have eh : w.length = H.dist (p x) (p y) := by
    simpa only [SimpleGraph.Walk.length_map] using! treeMetricPath hu
      (SimpleGraph.Walk.IsPath.map (f := g) p.injective hw)
  exact eg.symm.trans eh

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {x y a : V}

def TreeCensusEvent (G : SimpleGraph V) (a x y : V) (k : ℕ) : Prop :=
  x ≠ a ∧ y ≠ a ∧ ∃ w : (treeCut G a).Walk x y, w.IsPath ∧ w.length = k

theorem treeCensusMap {p : Equiv.Perm V} (hp : TreeCardMap G H a p) {k : ℕ}
    (h : TreeCensusEvent G a x y k) : TreeCensusEvent H (p a) (p x) (p y) k := by
  obtain ⟨h₁,h₂,w,hw,he⟩ := h
  let f : treeCut G a →g treeCut H (p a) :=
    ⟨p, fun {_ _} e => ⟨p.injective.ne e.1,p.injective.ne e.2.1,(hp _ _ e.1 e.2.1).mp e.2.2⟩⟩
  exact ⟨p.injective.ne h₁, p.injective.ne h₂, w.map f,
    SimpleGraph.Walk.IsPath.map (f := f) p.injective hw, by rwa [SimpleGraph.Walk.length_map]⟩

theorem treeCensusAvoid {w : (treeCut G a).Walk x y} (hx : x ≠ a) :
    a ∉ w.support := by
  induction w with
  | nil => simpa using hx.symm
  | cons e w ih => simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                   exact not_or.mpr ⟨hx.symm,ih e.2.1⟩

theorem treeCensusIff (ht : G.IsTree) {w : G.Walk x y} (hw : w.IsPath) (k : ℕ) :
    TreeCensusEvent G a x y k ↔ a ∉ w.support ∧ G.dist x y = k := by
  let f : treeCut G a →g G := ⟨id, fun {_ _} e => e.2.2⟩
  have eq (u : (treeCut G a).Walk x y) (hu : u.IsPath) : u.map f = w :=
    (ht.existsUnique_path x y).unique (SimpleGraph.Walk.IsPath.map (f := f)
      Function.injective_id hu) hw
  rw [← treeMetricPath ht hw]
  constructor
  · rintro ⟨hx,_,u,hu,hk⟩
    rw [← eq u hu,SimpleGraph.Walk.length_map,SimpleGraph.Walk.support_map]
    refine ⟨?_,hk⟩
    change a ∉ u.support.map id
    simpa using treeCensusAvoid (w := u) hx
  · rintro ⟨ha,hk⟩
    obtain ⟨u,hu⟩ := (treeWalk_avoids w ha).exists_isPath
    exact ⟨fun e => ha (e ▸ w.start_mem_support),fun e => ha (e ▸ w.end_mem_support),u,hu,
      by rwa [← eq u hu,SimpleGraph.Walk.length_map] at hk⟩

variable [Fintype V]

noncomputable def treeCensus (G : SimpleGraph V) (a : V) (k : ℕ) : ℕ := by
  classical
  exact ∑ x, ∑ y, if TreeCensusEvent G a x y k then 1 else 0

noncomputable def treePairs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ x, ∑ y, if G.dist x y = k then 1 else 0

theorem treeCensusIso {b : V} (h : CardIso G H a b) (k : ℕ) :
    treeCensus G a k = treeCensus H b k := by
  classical
  obtain ⟨p,rfl,hp⟩ := h
  have hr : TreeCardMap H G (p a) p.symm := by
    intro i j hi hj
    simpa using (hp (p.symm i) (p.symm j) (by simpa [Equiv.symm_apply_eq] using hi)
      (by simpa [Equiv.symm_apply_eq] using hj)).symm
  unfold treeCensus
  refine Fintype.sum_equiv p _ _ fun x => Fintype.sum_equiv p _ _ fun y => ?_
  have e : TreeCensusEvent G a x y k ↔ TreeCensusEvent H (p a) (p x) (p y) k :=
    ⟨treeCensusMap hp, fun h' => by simpa using treeCensusMap hr h'⟩
  simp [e]

theorem treeCensusTotal (ht : G.IsTree) (k : ℕ) :
    ∑ a, treeCensus G a k = (Fintype.card V - (k + 1)) * treePairs G k := by
  classical
  unfold treeCensus treePairs
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨w,hw,he⟩ := (ht.connected x y).exists_path_of_dist
  by_cases e : G.dist x y = k
  · simp only [treeCensusIff ht hw,e,and_true,↓reduceIte,mul_one]
    simp_rw [← List.mem_toFinset]
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
      Finset.filter_notMem_eq_sdiff,← Finset.compl_eq_univ_sdiff,Finset.card_compl,
      List.toFinset_card_of_nodup hw.support_nodup,w.length_support,he,e]
  · simp [treeCensusIff ht hw,e]

theorem treePairRecovery (ht : G.IsTree) (hu : H.IsTree) (hd : SameVDeck G H)
    {k : ℕ} (hk : k + 1 < Fintype.card V) : treePairs G k = treePairs H k := by
  obtain ⟨q,hq⟩ := hd
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hk)
  rw [← treeCensusTotal ht,← treeCensusTotal hu]
  exact Fintype.sum_equiv q _ _ fun x => treeCensusIso (hq x) k

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {x y a : V}

noncomputable def treeShell (G : SimpleGraph V) (a : V) (k : ℕ) : ℕ :=
  ∑ x, if G.dist a x = k then 1 else 0

theorem treePairsSplit (ht : G.IsTree) (hv : valence G a = 1) {k : ℕ} (hk : 0 < k) :
    treePairs G k = treeCensus G a k + treeShell G a k + treeShell G a k := by
  classical
  have row : treeShell G a k = ∑ x, ∑ y,
      if x = a then (if G.dist x y = k then 1 else 0) else 0 := by
    simp [treeShell]
  have col : treeShell G a k = ∑ x, ∑ y,
      if y = a then (if G.dist x y = k then 1 else 0) else 0 := by
    simp [treeShell, SimpleGraph.dist_comm (u := a)]
  conv_rhs =>
    lhs
    rhs
    rw [row]
  conv_rhs => rhs; rw [col]
  unfold treePairs treeCensus
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · simp [hy,TreeCensusEvent,hk.ne]
    · simp [hy,TreeCensusEvent]
  by_cases hy : y = a
  · simp [hy,hx,TreeCensusEvent]
  obtain ⟨w,hw⟩ := ht.connected.exists_isPath x y
  simp [treeCensusIff ht hw,treeLeafAvoid ht hv hx hy hw,hx,hy]

theorem treeLeafShell (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hd : SameVDeck G H) (hv : valence G x = 1) (h : CardIso G H x y)
    {k : ℕ} (hk : k + 1 < Fintype.card V) : treeShell G x k = treeShell H y k := by
  classical
  have hu := (treeRecognizable hn hd).mp ht
  by_cases h₀ : k = 0
  · simp [treeShell,h₀,treeMetricZero ht,treeMetricZero hu]
  have e := treePairRecovery ht hu hd hk
  have hw := (deletedDegree hn hd h).symm.trans hv
  rw [treePairsSplit ht hv (Nat.pos_of_ne_zero h₀),
    treePairsSplit hu hw (Nat.pos_of_ne_zero h₀),treeCensusIso h] at e
  omega

theorem treeShellSingleton (G : SimpleGraph V) (a : V) (k : ℕ) :
    treeShell G a k = 1 ↔ ∃! x, G.dist a x = k := by
  classical
  rw [treeShell,Finset.sum_boole,Nat.cast_id,Finset.card_eq_one]
  constructor
  · rintro ⟨x,h⟩
    have e (z) : G.dist a z = k ↔ z = x := by
      simpa using (show z ∈ Finset.univ.filter (fun w => G.dist a w = k) ↔ z ∈ ({x} : Finset V)
        by rw [h])
    exact ⟨x,(e x).mpr rfl, fun y hy => (e y).mp hy⟩
  · rintro ⟨x,hx,hu⟩
    refine ⟨x,?_⟩
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hu z,fun e => e.symm ▸ hx⟩

theorem treeShellPositive (G : SimpleGraph V) (a : V) (k : ℕ) :
    0 < treeShell G a k ↔ ∃ x, G.dist a x = k := by
  classical
  simp [treeShell,Finset.sum_boole,Finset.card_pos,Finset.Nonempty]

end GraphReconstructionDeckAndAlgebraicSystems
