import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpFraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def starCenter (y : V) : Prop :=
  ∀ w ∈ nbr G (low G) y, (nbr G (high G) w).card = 2

noncomputable def cleanLeaves : Finset V := by
  classical
  exact (ports G (high G) (low G)).filter (fun x =>
    ∀ y ∈ low G, G.Adj x y → starCenter G y → ∀ z ∈ high G,
      (nbr G Finset.univ z).card = 4 → G.Adj x z → ¬ G.Adj y z)

noncomputable def markedLeaves : Finset V := by
  classical
  exact ports G (high G) (low G) \ cleanLeaves G

theorem leafSplit :
    (markedLeaves G).card + (cleanLeaves G).card = (ports G (high G) (low G)).card := by
  classical
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem splitDegree (h : MinThree G) (x : V) (hx : x ∈ low G) :
    (nbr G (low G) x).card + (nbr G (high G) x).card = 3 := by
  classical
  obtain ⟨hu,hd⟩ := partitionDegrees G h
  have eq : nbr G (low G) x ∪ nbr G (high G) x = nbr G Finset.univ x := by
    have he : nbr G (low G) x ∪ nbr G (high G) x = nbr G (low G ∪ high G) x := by
      ext y
      simp only [memNbr,Finset.mem_union]
      tauto
    rw [he,hu]
  have dis := Disjoint.mono (nbrSub G _ x) (nbrSub G _ x) hd
  rw [← Finset.card_union_of_disjoint dis,eq]
  exact (memLow G x).mp hx

theorem deletionTest (h : OrderMinimal G) (s : Finset V) (ne : s.Nonempty)
    (outside : ∃ z, z ∉ s) :
    ∃ x, x ∉ s ∧ (nbr G Finset.univ x).card ≤ 2 + (nbr G s x).card := by
  classical
  obtain ⟨z,hz⟩ := outside
  have sm : sᶜ.card < Fintype.card V := by
    have pos := Finset.card_pos.mpr ne
    have le := Finset.card_le_univ s
    rw [Finset.card_compl]
    omega
  obtain ⟨x,hx,d⟩ := smallerCore G h G h.1.2 sᶜ sm ⟨z,Finset.mem_compl.mpr hz⟩
  refine ⟨x,Finset.mem_compl.mp hx,?_⟩
  have sub : nbr G Finset.univ x ⊆ nbr G sᶜ x ∪ nbr G s x := by
    intro a ha
    simp only [memNbr,Finset.mem_union,Finset.mem_compl] at ha ⊢
    tauto
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem starPruning (h : OrderMinimal G) (v : V) (hv : v ∈ low G) :
    ∃ x ∈ nbr G (low G) v, x ∉ cleanLeaves G := by
  classical
  by_contra! allClean
  let s := insert v (nbr G (low G) v)
  have leaves (y : V) (hy : y ∈ nbr G (low G) v) :
      (nbr G (high G) y).card = 2 := (Finset.mem_filter.mp
        (Finset.mem_filter.mp (allClean y hy)).1).2
  have ss : s ⊆ low G := Finset.insert_subset hv (nbrSub _ _ _)
  obtain ⟨y,hy,ey⟩ := lowNeighbor G h v
  have he := leaves y ((memNbr _ _ _ _).mpr ⟨hy,ey⟩)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (nbr G (high G) y).card)
  have nz : z ∉ s := fun h' => Finset.disjoint_left.mp (partitionDegrees G h.1.1).2
    (ss h') ((memNbr _ _ _ _).mp hz).1
  obtain ⟨x,hx,loss⟩ := deletionTest G h s (Finset.insert_nonempty _ _) ⟨z,nz⟩
  have base := h.1.1.2 x
  have nx : x ≠ v := fun e => hx (e.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < (nbr G s x).card)
  obtain ⟨ws,ex⟩ := (memNbr _ _ _ _).mp hw
  have big : x ∈ high G := by
    by_contra hb
    rw [memHigh] at hb
    have xl := (memLow G x).mpr (by omega)
    rcases Finset.mem_insert.mp ws with rfl | hw'
    · exact hx (Finset.mem_insert_of_mem ((memNbr _ _ _ _).mpr ⟨xl,ex.symm⟩))
    have hl := leaves w hw'
    obtain ⟨wl,ew⟩ := (memNbr _ _ _ _).mp hw'
    have one := splitDegree G h.1.1 w wl
    have a : (nbr G (low G) w).card ≤ 1 := by omega
    exact nx (Finset.card_le_one.mp a x ((memNbr _ _ _ _).mpr ⟨xl,ex.symm⟩)
      v ((memNbr _ _ _ _).mpr ⟨hv,ew.symm⟩))
  have four : (nbr G Finset.univ x).card = 4 := by
    have maxOne := (neighborhoodMatching G (low G) (noFour G h.1) v x).resolve_right nx
    have sub : nbr G s x ⊆ insert v (nbr G (nbr G (low G) v) x) := by
      intro a ha
      simp only [memNbr,s,Finset.mem_insert] at ha ⊢
      tauto
    have a := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have b := (memHigh G x).mp big
    omega
  have tri (a : V) (ha : a ∈ nbr G (low G) v) (ea : G.Adj x a) : ¬ G.Adj x v := by
    have clean := (Finset.mem_filter.mp (allClean a ha)).2
    exact fun e => clean v hv ((memNbr _ _ _ _).mp ha).2.symm leaves x big four ea.symm e.symm
  have maxOne : (nbr G s x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ua,ea⟩ := (memNbr _ _ _ _).mp ha
    obtain ⟨ub,eb⟩ := (memNbr _ _ _ _).mp hb
    rcases Finset.mem_insert.mp ua with rfl | ua <;>
      rcases Finset.mem_insert.mp ub with rfl | ub
    · rfl
    · exact (tri b ub eb ea).elim
    · exact (tri a ua ea eb).elim
    · exact oneCommon (noFour G h.1) nx ea ((memNbr _ _ _ _).mp ua).2
        eb ((memNbr _ _ _ _).mp ub).2
  rw [memHigh] at big
  omega

theorem starFraction (h : Minimal G) :
    8 * Fintype.card V + (isolatedLow G).card +
    2 * (volume G (low G) (high G) - 4 * (high G).card) ≤
    11 * (low G).card + (markedLeaves G).card := by
  classical
  have localBound (v : V) (hv : v ∈ low G) :
      (nbr G (cleanLeaves G) v).card + (nbr G (high G) v).card ≤ 2 := by
    have sub : cleanLeaves G ⊆ low G :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have sn : nbr G (cleanLeaves G) v ⊆ nbr G (low G) v := by
      intro x hx
      obtain ⟨a,b⟩ := (memNbr _ _ _ _).mp hx
      exact (memNbr _ _ _ _).mpr ⟨sub a,b⟩
    obtain ⟨x,hx,hn⟩ := starPruning G h.1 v hv
    have strict := Finset.card_lt_card (show nbr G (cleanLeaves G) v ⊂ nbr G (low G) v from
      ⟨sn, fun hs => hn ((memNbr _ _ _ _).mp (hs hx)).1⟩)
    have := splitDegree G h.1.1.1 v hv
    omega
  have cap := Finset.sum_le_sum (s := low G) localBound
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at cap
  change volume G (low G) (cleanLeaves G) + volume G (low G) (high G) ≤ _ at cap
  rw [exchange G (low G) (cleanLeaves G)] at cap
  have count := volMin G (cleanLeaves G) (low G) 1 (by
    intro v hv
    obtain ⟨x,hx,e⟩ := lowNeighbor G h.1 v
    exact Finset.card_pos.mpr ⟨x,(memNbr _ _ _ _).mpr ⟨hx,e⟩⟩)
  have a := incidenceIdentity G h
  have b := totalCount G h.1.1.1
  have c := leafSplit G
  have d := incidence G h.2
  omega

theorem triangleFreeFraction (h : Minimal G)
    (free : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) :
    8 * Fintype.card V ≤ 11 * (low G).card := by
  classical
  have eq : markedLeaves G = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hx
    exact hn (Finset.mem_filter.mpr ⟨hp,fun y _ a _ z _ _ b c => free x y z a c b.symm⟩)
  have := starFraction G h
  rw [eq,Finset.card_empty] at this
  omega

theorem noQuarticStar (h : Minimal G)
    (no : ∀ y ∈ low G, starCenter G y → ∀ z, (nbr G Finset.univ z).card = 4 →
      G.Adj y z → ∀ x ∈ low G, G.Adj x y → ¬ G.Adj x z) :
    8 * Fintype.card V + (isolatedLow G).card +
    2 * (volume G (low G) (high G) - 4 * (high G).card) ≤ 11 * (low G).card := by
  classical
  have eq : markedLeaves G = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hx
    have xl := (Finset.mem_filter.mp hp).1
    exact hn (Finset.mem_filter.mpr
      ⟨hp,fun y yl a c z _ f b d => no y yl c z f d x xl a b⟩)
  simpa only [eq,Finset.card_empty,add_zero] using starFraction G h

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.leafSplit
#print axioms ErdosGyarfasPowerOfTwoCycles.splitDegree
#print axioms ErdosGyarfasPowerOfTwoCycles.deletionTest
#print axioms ErdosGyarfasPowerOfTwoCycles.starPruning
#print axioms ErdosGyarfasPowerOfTwoCycles.starFraction
#print axioms ErdosGyarfasPowerOfTwoCycles.triangleFreeFraction
#print axioms ErdosGyarfasPowerOfTwoCycles.noQuarticStar
