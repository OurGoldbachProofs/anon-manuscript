import TutteFlowBoundaryPotentialSystems.TfbShoreDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type}

section Definitions
variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Every bipartition avoiding the internal edges is constant on the shore. -/
def Linked (G : Network V E) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∀ Y : Finset V,
    (∀ e, G.src e ∈ X → G.tgt e ∈ X → (G.src e ∈ Y ↔ G.tgt e ∈ Y)) →
    ∀ u ∈ X, ∀ v ∈ X, u ∈ Y ↔ v ∈ Y

def Essential (G : Network V E) (X : Finset V) : Prop :=
  (spanEdges G X).Nonempty ∧ (spanEdges G Xᶜ).Nonempty

def EssentialBond (G : Network V E) (X : Finset V) : Prop :=
  Essential G X ∧ Linked G X ∧ Linked G Xᶜ

/-- Excludes essential bonds of sizes in the half-open interval. -/
def Gap (G : Network V E) (lo hi : ℕ) : Prop :=
  ∀ X, EssentialBond G X → lo ≤ (rim G X).card → hi ≤ (rim G X).card

def contact (G : Network V E) (A B : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (G.src e ∈ A ∧ G.tgt e ∈ B) ∨
    (G.src e ∈ B ∧ G.tgt e ∈ A))

/-- A strict upper bound for every packing. Each edge occurrence can collect its
    symmetric nonnegative charge once, only for a unique contact of two shores. -/
def Budget (G : Network V E) (n : ℤ) : Prop :=
  ∀ (I : Type) (S : I → Finset V), (∀ i, Linked G (S i)) →
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    ∀ w : E → ℤ, (∀ e, w e = 0 ∨ ∃ i j, i ≠ j ∧ G.src e ∈ S i ∧ G.tgt e ∈ S j ∧
      (contact G (S i) (S j)).card = 1 ∧ w e = bill (rim G (S i)).card (rim G (S j)).card) →
    ∑ e, w e < n

end Definitions

theorem linked_one (G : Network V E) (a : V) : Linked G {a} := by
  refine ⟨Finset.singleton_nonempty a, ?_⟩
  intro Y _ u hu v hv
  simp only [Finset.mem_singleton] at hu hv
  rw [hu, hv]

variable [DecidableEq V] [Fintype E]

theorem linked_pair (G : Network V E) (a b : V) (h : (spanEdges G {a,b}).Nonempty) :
    Linked G {a,b} := by
  obtain ⟨e,he⟩ := h
  simp only [spanEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨⟨a, by simp⟩, ?_⟩
  intro Y hy u hu v hv
  have he' := hy e he.1 he.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hu hv
  grind

theorem contact_singletons (G : Network V E) (a b : V) (hne : a ≠ b) :
    contact G {a} {b} = spanEdges G {a,b} := by
  ext e
  simp only [contact, spanEdges, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem singleton_budget [DecidableEq E] {G : Network V E} (h : Thin G)
    {n : ℤ} (hb : Budget G n) (X : Finset V) : localCost G X < n := by
  let w := fun e => if e ∈ spanEdges G X then bill (deg G (G.src e)) (deg G (G.tgt e)) else 0
  have eq : (∑ e, w e) = localCost G X := by
    unfold w localCost
    rw [← Finset.sum_filter]
    simp
  rw [← eq]
  refine hb V (fun v => {v}) (linked_one G) (by simp) w ?_
  intro e
  by_cases hmem : e ∈ spanEdges G X
  · right
    have hne := (Finset.mem_filter.mp hmem).2.2.2
    refine ⟨G.src e, G.tgt e, hne, by simp, by simp, ?_, by simp [w, hmem, deg]⟩
    rw [contact_singletons _ _ _ hne]
    apply le_antisymm (h _ _)
    exact Finset.card_pos.mpr ⟨e, by simp [spanEdges, hne]⟩
  · exact Or.inl (by simp [w, hmem])

theorem rim_flip [Fintype V] (G : Network V E) (X : Finset V) : rim G Xᶜ = rim G X := by
  ext e
  simp [rim, not_iff_not]

theorem rim_all [Fintype V] (G : Network V E) : rim G Finset.univ = ∅ := by
  simp [rim]

theorem span_sub {G : Network V E} {X Y : Finset V} (h : X ⊆ Y) :
    spanEdges G X ⊆ spanEdges G Y := by
  intro e he
  obtain ⟨hu, hs, ht, hn⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hu,h hs,h ht,hn⟩

theorem span_two {G : Network V E} {X : Finset V} (h : (spanEdges G X).Nonempty) :
    1 < X.card := by
  obtain ⟨e, he⟩ := h
  obtain ⟨_, hs, ht, hn⟩ := Finset.mem_filter.mp he
  exact Finset.one_lt_card.mpr ⟨G.src e,hs,G.tgt e,ht,hn⟩

variable [Fintype V]

theorem rim_lower {G : Network V E} (h : EdgeConnected G 4) {X : Finset V}
    (hi : X.Nonempty) (ho : Xᶜ.Nonempty) : 4 ≤ (rim G X).card := by
  let p := fun v => decide (v ∈ X)
  have eq : cut G p = (rim G X).card := by
    unfold cut rim
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp [p, decide_eq_decide, ite_not]
  rw [← eq]
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := ho
  exact h p ⟨u, by simp [p, hu]⟩ ⟨v, by simp [p, Finset.mem_compl.mp hv]⟩

theorem min_degree {G : Network V E} (h : EdgeConnected G 4) (hV : 1 < Fintype.card V)
    (a : V) : 4 ≤ deg G a := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_ne (s := Finset.univ) (by simpa) a
  exact rim_lower h (Finset.singleton_nonempty a) ⟨b, by simp [hb]⟩

theorem essential_reverse {G : Network V E} {X : Finset V}
    (h : Essential G X) : Essential G Xᶜ :=
  ⟨h.2, by rw [compl_compl]; exact h.1⟩

theorem strict_piece {G : Network V E} (hc : EdgeConnected G 4) {X Y : Finset V}
    (none : ∀ e, G.src e ∈ X → G.tgt e ∈ X → (G.src e ∈ Y ↔ G.tgt e ∈ Y))
    (hy : (X ∩ Y).Nonempty) (hn : (X ∩ Yᶜ).Nonempty) :
    (rim G (X ∩ Y)).card < (rim G X).card := by
  have sub : rim G (X ∩ Y) ⊆ rim G X := by
    intro e he
    have := none e
    simp only [rim, Finset.mem_filter, Finset.mem_inter] at he ⊢
    tauto
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset sub]
  obtain ⟨v,hv⟩ := hy
  have pos := rim_lower hc hn ⟨v, by
    simp only [Finset.mem_inter, Finset.mem_compl] at hv ⊢
    tauto⟩
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (rim G (X ∩ Yᶜ)).card by omega)
  refine ⟨e, ?_⟩
  have := none e
  simp only [rim, Finset.mem_filter, Finset.mem_inter, Finset.mem_compl] at he ⊢
  tauto

theorem minimal_linked {G : Network V E} (hc : EdgeConnected G 4) {X : Finset V}
    (hx : Essential G X)
    (hm : ∀ S, Essential G S → (rim G X).card ≤ (rim G S).card) :
    Linked G X := by
  have pos := span_two hx.1
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  intro Y none u hu v hv
  have rule (Z : Finset V)
      (hz : ∀ e, G.src e ∈ X → G.tgt e ∈ X → (G.src e ∈ Z ↔ G.tgt e ∈ Z))
      (h₁ : (X ∩ Z).Nonempty) (h₂ : (X ∩ Zᶜ).Nonempty) :
      ∀ e ∈ spanEdges G X, G.src e ∉ Z := by
    intro e he hs
    obtain ⟨he',ha,hb,ne⟩ := Finset.mem_filter.mp he
    have hem : Essential G (X ∩ Z) := by
      refine ⟨⟨e, Finset.mem_filter.mpr ⟨he', Finset.mem_inter.mpr ⟨ha,hs⟩,
        Finset.mem_inter.mpr ⟨hb, (hz e ha hb).mp hs⟩, ne⟩⟩, ?_⟩
      exact hx.2.mono (span_sub (compl_le_compl (Finset.inter_subset_left : X ∩ Z ⊆ X)))
    exact (strict_piece hc hz h₁ h₂).not_ge (hm _ hem)
  have both (a b : V) (ha : a ∈ X) (hb : b ∈ X) (ha' : a ∈ Y) : b ∈ Y := by
    by_contra hb'
    obtain ⟨e,he⟩ := hx.1
    have yes : (X ∩ Y).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha,ha'⟩⟩
    have no : (X ∩ Yᶜ).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_compl.mpr hb'⟩⟩
    apply rule Yᶜ (by
      intro i hi hj
      simp only [Finset.mem_compl, none i hi hj]) no (by rwa [compl_compl]) e he
    exact Finset.mem_compl.mpr (rule Y none yes no e he)
  exact ⟨both _ _ hu hv, both _ _ hv hu⟩

/-- Minimize the cut size over all bipartitions having a genuine edge on both
    sides. Splitting a disconnected shore would strictly improve the minimum. -/
theorem extract_bond {G : Network V E} (hc : EdgeConnected G 4) (X : Finset V)
    (hx : Essential G X) : ∃ S, EssentialBond G S ∧ (rim G S).card ≤ (rim G X).card := by
  classical
  let A := Finset.univ.filter (Essential G)
  have ma : ∀ S, S ∈ A ↔ Essential G S := by simp [A]
  obtain ⟨S,hs,hmin⟩ := Finset.exists_min_image A (fun S => (rim G S).card)
    ⟨X, (ma X).mpr hx⟩
  have eS := (ma S).mp hs
  have mm : ∀ U, Essential G U → (rim G S).card ≤ (rim G U).card :=
    fun U hU => hmin U ((ma U).mpr hU)
  exact ⟨S, ⟨eS, minimal_linked hc eS mm, minimal_linked hc (essential_reverse eS)
    (by rw [rim_flip]; exact mm)⟩, mm X hx⟩

theorem tiny_linked [DecidableEq E] {G : Network V E} (hc : EdgeConnected G 4)
    {X : Finset V} (hx : X.Nonempty) (hs : (rim G X).card < 8) : Linked G X := by
  refine ⟨hx, ?_⟩
  intro Y h u hu v hv
  have key (a b : V) (ha : a ∈ X) (hb : b ∈ X) (hay : a ∈ Y) : b ∈ Y := by
    by_contra hby
    have yes : (X ∩ Y).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha,hay⟩⟩
    have no : (X ∩ Yᶜ).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_compl.mpr hby⟩⟩
    have l := rim_lower hc yes ⟨b, by simp [hby]⟩
    have r := rim_lower hc no ⟨a, by simp [hay]⟩
    have sub : rim G (X ∩ Y) ∪ rim G (X ∩ Yᶜ) ⊆ rim G X := by
      intro e he
      have := h e
      simp only [Finset.mem_union, rim, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_compl] at he ⊢
      tauto
    have dis : Disjoint (rim G (X ∩ Y)) (rim G (X ∩ Yᶜ)) := by
      apply Finset.disjoint_left.mpr
      intro e he
      have := h e
      simp only [rim, Finset.mem_filter, Finset.mem_inter, Finset.mem_compl] at he ⊢
      tauto
    have bound := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at bound
    omega
  exact ⟨key _ _ hu hv, key _ _ hv hu⟩

theorem tiny_bond [DecidableEq E] {G : Network V E} (hc : EdgeConnected G 4)
    {X : Finset V} (h : Essential G X) (hs : (rim G X).card ≤ 5) : EssentialBond G X := by
  have a := span_two h.1
  have b := span_two h.2
  exact ⟨h, tiny_linked hc (Finset.card_pos.mp (by omega)) (by omega),
    tiny_linked hc (Finset.card_pos.mp (by omega)) (by rw [rim_flip]; omega)⟩

end Tfb
