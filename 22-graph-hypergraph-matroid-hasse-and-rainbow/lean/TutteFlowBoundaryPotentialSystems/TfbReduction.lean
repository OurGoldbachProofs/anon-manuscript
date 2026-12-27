import TutteFlowBoundaryPotentialSystems.TfbRooted
import TutteFlowBoundaryPotentialSystems.TfbPatching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

theorem degree_inside_bound {G : Network V E} (h : Thin G)
    {X : Finset V} (u : V) (hu : u ∈ X) :
    deg G u ≤ (rim G X ∩ rim G {u}).card + (X.card - 1) := by
  let A := fun v => spanEdges G {u,v}
  have sub : rim G {u} ⊆ (rim G X ∩ rim G {u}) ∪ (X.erase u).biUnion A := by
    intro e he
    apply Finset.mem_union.mpr
    by_cases hc : e ∈ rim G X
    · exact Or.inl (Finset.mem_inter.mpr ⟨hc,he⟩)
    right
    simp only [rim, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      not_not] at he hc
    apply Finset.mem_biUnion.mpr
    by_cases hs : G.src e = u
    · refine ⟨G.tgt e, ?_, ?_⟩
      · simp only [Finset.mem_erase]
        grind
      · simp only [A, spanEdges, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton]
        grind
    · refine ⟨G.src e, ?_, ?_⟩
      · simp only [Finset.mem_erase]
        grind
      · simp only [A, spanEdges, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton]
        grind
  have lim : ((X.erase u).biUnion A).card ≤ X.card - 1 := by
    calc
      _ ≤ ∑ v ∈ X.erase u, (A v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ X.erase u, 1 := Finset.sum_le_sum fun v _ => h u v
      _ = X.card - 1 := by simp [Finset.card_erase_of_mem hu]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left lim _))

theorem thin_shore_large {G : Network V E} (thin : Thin G) {X : Finset V}
    (two : 1 < X.card) (mind : ∀ v ∈ X, 4 ≤ deg G v) (small : (rim G X).card ≤ 5) :
    4 ≤ X.card := by
  let D := fun v => rim G X ∩ rim G {v}
  have pair : (↑X : Set V).PairwiseDisjoint D := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e ea eb
    change a ∈ X at ha
    change b ∈ X at hb
    simp only [D, Finset.mem_inter, rim, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ea eb
    grind
  have sub : X.biUnion D ⊆ rim G X := by
    intro e he
    obtain ⟨_,_,he'⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp he').1
  have sum : X.card * (5-X.card) ≤ 5 := by
    calc
      _ = ∑ _v ∈ X, (5-X.card) := by simp
      _ ≤ ∑ v ∈ X, (D v).card := by
        apply Finset.sum_le_sum
        intro v hv
        have := degree_inside_bound thin v hv
        have := mind v hv
        unfold D
        omega
      _ = (X.biUnion D).card := (Finset.card_biUnion pair).symm
      _ ≤ 5 := (Finset.card_le_card sub).trans small
  by_contra low
  have cases' : X.card = 2 ∨ X.card = 3 := by omega
  rcases cases' with e | e <;> rw [e] at sum <;> contradiction

variable [Fintype V]

theorem from_large_essential {mark : ℕ} (step : ShoreStep mark) (G : Network V E) (K : ℕ)
    (minK : min 20 mark ≤ K) (h : EdgeConnected G 4)
    (cutK : ∀ X, Essential G X → K ≤ (rim G X).card)
    (thin : Thin G) (cost : localCost G Finset.univ < 72675 ∨ mark ≤ K) :
    GroupConnected G (ZMod 3) := by
  by_cases hV : Fintype.card V ≤ 1
  · exact tiny_connected G hV
  have dvd := min_degree h (lt_of_not_ge hV)
  have big : 4 ≤ (Finset.univ : Finset V).card := thin_shore_large thin
    (by rw [Finset.card_univ]; omega) (fun v _ => dvd v) (by simp [rim_all])
  apply whole_solid
  exact step G _ K thin big (fun v _ => dvd v) (by simp [rim_all])
    (fun S _ h₁ h₂ => cutK S ⟨h₁,h₂.mono Finset.sdiff_subset⟩) minK (by simpa [rim_all])

theorem simple_from_shore {mark : ℕ} (step : ShoreStep mark) (G : Network V E) (K : ℕ)
    (minK : min 20 mark ≤ K) (h : EdgeConnected G 4)
    (gap : Gap G 0 K) (thin : Thin G)
    (cost : localCost G Finset.univ < 72675 ∨ mark ≤ K) :
    GroupConnected G (ZMod 3) := by
  refine from_large_essential step G K minK h ?_ thin cost
  intro X hx
  obtain ⟨S,hs,hle⟩ := extract_bond h X hx
  exact (gap S hs (Nat.zero_le _)).trans hle


theorem from_shore {mark : ℕ} (step : ShoreStep mark) (G : Network V E) (K : ℕ)
    (minK : min 20 mark ≤ K) (h : EdgeConnected G 4) (gap : Gap G 6 K)
    (budget : Budget G 55575 ∨ mark ≤ K) : GroupConnected G (ZMod 3) := by
  classical
  have main : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (J : Network W E),
      Fintype.card W = n → EdgeConnected J 4 → Gap J 6 K →
        (Budget J 55575 ∨ mark ≤ K) → GroupConnected J (ZMod 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ J order hc hg hb
      by_cases tiny : Fintype.card W ≤ 1
      · exact tiny_connected J tiny
      have hd := min_degree hc (lt_of_not_ge tiny)
      have shrink (X : Finset W) (big : 1 < X.card) (link : Linked J X)
          (solution : Solid J X) : GroupConnected J (ZMod 3) := by
        obtain ⟨a,ha⟩ := link.1
        let p := foldTo X a
        have onto := fold_onto X a
        have fib := fold_fibers ha link
        have lt : Fintype.card (Kept X a) < n := order ▸ fold_smaller a big
        exact repair_fold ha solution (ih _ lt (folded J p) rfl
          (folded_connected p onto hc) (folded_gap p onto fib hg)
          (hb.imp_left (folded_budget p onto fib)))
      by_cases thin : Thin J
      · have cost (X : Finset W) (small : (rim J X).card ≤ 5) :
            localCost J X + 3420 * (rim J X).card < 72675 ∨ mark ≤ K := by
          refine hb.imp_left (fun bound => ?_)
          have := singleton_budget thin bound X
          omega
        let A := Finset.univ.filter (fun X => EssentialBond J X ∧ (rim J X).card ≤ 5)
        have member (X : Finset W) : X ∈ A ↔ EssentialBond J X ∧ (rim J X).card ≤ 5 := by
          simp [A]
        by_cases has : A.Nonempty
        · obtain ⟨X,hX,least⟩ := Finset.exists_min_image A Finset.card has
          obtain ⟨bond,small⟩ := (member X).mp hX
          have minX : ∀ U, EssentialBond J U → (rim J U).card ≤ 5 → X.card ≤ U.card :=
            fun U hU hs => least _ ((member U).mpr ⟨hU,hs⟩)
          have two := span_two bond.1.1
          have large := thin_shore_large thin two (fun v _ => hd v) small
          exact shrink X two bond.2.1 (step J X K thin large (fun v _ => hd v) small
            (within_least_shore hc hg bond minX) minK (cost X small))
        · have high : Gap J 0 K := by
            intro X hX _
            apply hg _ hX
            by_contra! low
            exact has ⟨X, (member X).mpr ⟨hX, Nat.le_of_lt_succ low⟩⟩
          have all := cost Finset.univ (by simp [rim_all])
          exact simple_from_shore step J K minK hc high thin (by simpa [rim_all] using all)
      · unfold Thin at thin
        push Not at thin
        obtain ⟨a,b,hpar⟩ := thin
        have someEdge := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hpar)
        have two := span_two someEdge
        have ne : a ≠ b := by
          intro eq
          simp [eq] at two
        exact shrink _ two (linked_pair J a b someEdge) (parallel_solid ne hpar)
  exact main _ G rfl h gap budget

end Tfb
