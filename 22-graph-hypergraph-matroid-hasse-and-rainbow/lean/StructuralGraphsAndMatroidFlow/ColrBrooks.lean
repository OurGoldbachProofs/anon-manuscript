module

public import StructuralGraphsAndMatroidFlow.ColrGreedy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma greedy_regular (h : G.Connected) (hd : ∀ v, G.degree v ≤ d) (hpos : 0 < d)
    (bad : ¬ G.Colorable d) : G.IsRegularOfDegree d := by
  intro v
  refine le_antisymm (hd v) (le_of_not_gt ?_)
  intro hv
  obtain ⟨c, hc⟩ := greedy_proper h hd hpos (univ.erase v)
    (fun e => notMem_erase v univ (e.symm ▸ mem_univ v))
  have hc' : Painted G (univ.erase v ∪ ∅) c := by simpa using hc
  obtain ⟨f, hf, _⟩ := greedy_step (notMem_empty v) hc'
    (card_image_le.trans_lt ((card_le_card inter_subset_left).trans_lt hv))
  rw [union_empty] at hf
  exact bad hf.full

lemma cross_sum (r : G.IsRegularOfDegree 2) {A B : Finset V} {v a : V}
    (ha : a ∈ A) (h : ∀ x ∈ A, v ∉ B ∧ (∀ y, G.Adj x y → y = v ∨ y ∈ B) ∧
      (G.Adj x v ↔ x = a)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) + 1 = A.card * 2 := by
  have hs : ∀ x ∈ A, (B.filter (G.Adj x)).card + (if x = a then 1 else 0) = 2 := by
    intro x hx
    obtain ⟨hv, hm, he⟩ := h x hx
    have eq : G.neighborFinset x = if x = a then insert v (B.filter (G.Adj x))
        else B.filter (G.Adj x) := by
      ext y
      rw [mem_neighborFinset]
      split
      · rename_i h'
        rw [mem_insert, mem_filter]
        exact ⟨fun hy => (hm y hy).imp_right (fun hy' => ⟨hy', hy⟩),
          fun hy => hy.elim (fun h'' => h''.symm ▸ he.mpr h') And.right⟩
      rename_i h'
      rw [mem_filter]
      exact ⟨fun hy => ⟨(hm y hy).resolve_left (fun hy' =>
        h' (he.mp (hy' ▸ hy))), hy⟩, And.right⟩
    have hdeg : (G.neighborFinset x).card = 2 := r x
    rw [eq] at hdeg
    split_ifs at * with h'
    · rwa [card_insert_of_notMem (fun hh => hv (mem_filter.mp hh).1)] at hdeg
    simpa using hdeg
  have hh := sum_congr (s₁ := A) rfl hs
  simpa [sum_add_distrib, ha] using hh

lemma two_regular_odd (h : G.Connected) (r : G.IsRegularOfDegree 2)
    (bad : ¬G.Colorable 2) : Odd (Fintype.card V) := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨c, hc⟩ := greedy_proper h (fun u => (r u).le) (by decide) (univ.erase v)
    (fun e => notMem_erase v univ (e.symm ▸ mem_univ v))
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (G.neighborFinset v).card = 2 from r v)
  have hd : ∀ x, G.Adj x v ↔ x = a ∨ x = b := by
    intro x
    rw [adj_comm, ← mem_neighborFinset, he, mem_insert, mem_singleton]
  have ha := (hd a).mpr (.inl rfl)
  have hb := (hd b).mpr (.inr rfl)
  have hne : c a ≠ c b := by
    intro eq
    have hc' : Painted G (univ.erase v ∪ ∅) c := by simpa using hc
    obtain ⟨f, hf, _⟩ := greedy_step (notMem_empty v) hc' (by
      simp [he, eq])
    rw [union_empty] at hf
    exact bad hf.full
  let T := univ.erase v
  let A := T.filter (fun x => c x = c a)
  let B := T.filter (fun x => c x ≠ c a)
  have heq : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → (c x = c a ↔ c y ≠ c a) := by
    intro x hx y hy hxy
    have h' := hc _ hx _ hy hxy
    generalize c x = i, c y = j, c a = k at *
    revert h'
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have sa := cross_sum (v := v) (a := a) (A := A) (B := B) r
    (by simp [A, T, ha.ne]) (by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      refine ⟨by simp [B, T], ?_, ?_⟩
      · intro y hxy
        apply or_iff_not_imp_left.mpr
        intro hy
        have hyt : y ∈ T := mem_erase.mpr ⟨hy, mem_univ _⟩
        exact mem_filter.mpr ⟨hyt, (heq _ hx _ hyt hxy).mp hx'⟩
      rw [hd]
      exact or_iff_left (fun he' => hne (hx'.symm.trans (congrArg c he'))))
  have sb := cross_sum (v := v) (a := b) (A := B) (B := A) r
    (by simp [B, T, hb.ne, hne.symm]) (by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      refine ⟨by simp [A, T], ?_, ?_⟩
      · intro y hxy
        apply or_iff_not_imp_left.mpr
        intro hy
        have hyt : y ∈ T := mem_erase.mpr ⟨hy, mem_univ _⟩
        exact mem_filter.mpr ⟨hyt, (heq _ hyt _ hx hxy.symm).mpr hx'⟩
      rw [hd]
      exact or_iff_right (fun he' => hx' (congrArg c he')))
  have eq : (∑ x ∈ A, (B.filter (G.Adj x)).card) =
      ∑ y ∈ B, (A.filter (G.Adj y)).card := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      (s := A) (t := B)).trans ?_
    apply sum_congr rfl
    intro y _
    congr 1
    ext x
    simp [bipartiteBelow, adj_comm]
  have eq' : A.card + B.card = T.card := card_filter_add_card_filter_not _
  have hv : T.card + 1 = Fintype.card V := (card_erase_add_one (mem_univ v)).trans card_univ
  refine ⟨A.card, ?_⟩
  omega

/-- Brooks in degree-bound form. Within a connected simple graph, the cycle
exception is expressed intrinsically by degree two and odd order. -/
theorem brooks_bound (h : G.Connected) (hne : G ≠ ⊤)
    (hcy : ¬(G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V)))
    (hd : ∀ v, G.degree v ≤ d) : G.Colorable d := by
  obtain ⟨v, a, b, ha, hb, hab, _⟩ := open_wedge h hne
  have hpair : ({a, b} : Finset V) ⊆ G.neighborFinset v :=
    insert_subset ((G.mem_neighborFinset ..).mpr ha)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr hb))
  have h2 : 2 ≤ d := by
    have := (card_le_card hpair).trans (hd v)
    rwa [card_pair hab] at this
  have hp : 0 < d := by omega
  by_contra bad
  have reg := greedy_regular h hd hp bad
  by_cases he : d = 2
  · subst d
    exact hcy ⟨reg, two_regular_odd h reg bad⟩
  have solid : ∀ u, Solid G (univ.erase u) :=
    fun u => by_contra fun ht => bad (greedy_cut h hd hp u ht)
  obtain ⟨x, y, z, hy, hz, hyz, hn, hs⟩ := brooks_pair
    (fun u => by rw [reg u]; omega) h hne solid
  let T := (univ.erase y).erase z
  have ht : T ∪ {y, z} = univ := by ext u; simp [T]; tauto
  obtain ⟨c, hc⟩ := greedy_toward hd hp T {y, z} (by simp [T, hyz, hyz.symm]) (by
    simp [hn, show ¬ G.Adj z y from fun h => hn h.symm]) (by
      intro S hS hn' hsh
      have eq := hs S hS hn' hsh
      subst S
      refine ⟨x, by simp [hy.ne, hz.ne], ?_⟩
      intro c hc
      rw [ht, inter_univ]
      apply lt_of_le_of_ne (card_image_le.trans (hd x))
      intro eq
      have hi := card_image_iff.mp (eq.trans (reg x).symm)
      exact hyz (hi ((G.mem_neighborFinset ..).mpr hy) ((G.mem_neighborFinset ..).mpr hz)
        ((hc y (by simp)).trans (hc z (by simp)).symm)))
  rw [ht] at hc
  exact bad hc.full

theorem brooks (h : G.Connected) (hne : G ≠ ⊤)
    (hcy : ¬(G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))) :
    G.chromaticNumber ≤ G.maxDegree :=
  (brooks_bound h hne hcy G.degree_le_maxDegree).chromaticNumber_le

end StructuralGraphsAndMatroidFlow
