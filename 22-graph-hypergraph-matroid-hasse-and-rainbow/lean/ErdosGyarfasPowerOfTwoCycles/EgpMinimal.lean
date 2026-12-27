import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

universe u
variable {V : Type u} (G : SimpleGraph V)

def cut (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
  symm := ⟨by rintro x y ⟨h,ha,hb⟩; exact ⟨h.symm, fun e => hb e.symm, fun e => ha e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cutStrict {a b : V} (e : G.Adj a b) : cut G a b < G :=
  ⟨fun _ _ h => h.1, fun h => (h a b e).2.1 ⟨rfl,rfl⟩⟩

variable [Fintype V]

def MinThree : Prop := Nonempty V ∧ ∀ x, 3 ≤ (nbr G Finset.univ x).card

def Counter : Prop := MinThree G ∧ ¬ HasPowerOfTwoCycle G

def EdgeMinimal : Prop := Counter G ∧ ∀ H : SimpleGraph V, H < G → ¬ Counter H

def OrderMinimal : Prop := Counter G ∧
  ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V → ¬ Counter H

def Minimal : Prop := OrderMinimal G ∧ EdgeMinimal G

noncomputable def high : Finset V := by
  classical
  exact Finset.univ.filter (fun x => 4 ≤ (nbr G Finset.univ x).card)

noncomputable def low : Finset V := by
  classical
  exact Finset.univ.filter (fun x => (nbr G Finset.univ x).card = 3)

theorem memHigh (x : V) : x ∈ high G ↔ 4 ≤ (nbr G Finset.univ x).card := by
  classical
  simp [high]

theorem memLow (x : V) : x ∈ low G ↔ (nbr G Finset.univ x).card = 3 := by
  classical
  simp [low]

theorem partitionDegrees (h : MinThree G) [DecidableEq V] :
    low G ∪ high G = Finset.univ ∧ Disjoint (low G) (high G) := by
  constructor
  · ext x
    have := h.2 x
    simp only [Finset.mem_union, memLow, memHigh, Finset.mem_univ, iff_true]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [memLow] at hx
    rw [memHigh] at hy
    omega

theorem totalCount (h : MinThree G) : (low G).card + (high G).card = Fintype.card V := by
  classical
  obtain ⟨hu,hd⟩ := partitionDegrees G h
  rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ]

theorem noFour (h : Counter G) : ¬ HasCycle G 4 := fun c => h.2 ⟨2,by decide,c⟩

theorem noEight (h : Counter G) : ¬ HasCycle G 8 := fun c => h.2 ⟨3,by decide,c⟩

theorem noSixteen (h : Counter G) : ¬ HasCycle G 16 := fun c => h.2 ⟨4,by decide,c⟩

theorem cutEdges [DecidableRel G.Adj] {a b : V} (e : G.Adj a b)
    [DecidableRel (cut G a b).Adj] : (cut G a b).edgeFinset.card < G.edgeFinset.card :=
  Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr (cutStrict G e))

theorem cutKeeps {a b : V} (h : MinThree G) (ha : a ∈ high G) (hb : b ∈ high G) :
    MinThree (cut G a b) := by
  classical
  refine ⟨h.1, fun x => ?_⟩
  have d := h.2 x
  rw [memHigh] at ha hb
  let y := if x = a then b else a
  by_cases hit : x = a ∨ x = b
  · have sub : nbr G Finset.univ x ⊆ insert y (nbr (cut G a b) Finset.univ x) := by
      intro w hw
      simp only [memNbr, Finset.mem_insert, cut, y] at hw ⊢
      split <;> grind
    have t := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rcases hit with rfl | rfl <;> omega
  · apply d.trans
    apply Finset.card_le_card
    intro w hw
    simp only [memNbr, cut] at hw ⊢
    grind

theorem independent (h : EdgeMinimal G) {x y : V} (hx : x ∈ high G)
    (hy : y ∈ high G) : ¬ G.Adj x y := by
  intro e
  apply h.2 _ (cutStrict G e)
  refine ⟨cutKeeps G h.1.1 hx hy, ?_⟩
  rintro ⟨k,hk,c⟩
  exact h.1.2 ⟨k,hk,cycleMono (cutStrict G e).le c⟩

theorem highNeighbors (h : EdgeMinimal G) (x : V) (hx : x ∈ high G) :
    nbr G (low G) x = nbr G Finset.univ x := by
  ext y
  simp only [memNbr, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro he
  have hn := independent G h hx (y := y)
  have hm := h.1.1.2 y
  rw [memLow]
  contrapose! hn
  exact ⟨(memHigh G y).mpr (by omega),he⟩

theorem lowExists (h : EdgeMinimal G) : (low G).Nonempty := by
  classical
  obtain ⟨v⟩ := h.1.1.1
  by_cases e : v ∈ high G
  · have ha := h.1.1.2 v
    rw [← highNeighbors G h _ e] at ha
    exact (Finset.card_pos.mp (by omega : 0 < (nbr G (low G) v).card)).mono (nbrSub _ _ _)
  · have := h.1.1.2 v
    rw [memHigh] at e
    exact ⟨v, (memLow G v).mpr (by omega)⟩

theorem smallerCore (h : OrderMinimal G) (F : SimpleGraph V)
    (bad : ¬ HasPowerOfTwoCycle F) (s : Finset V) (hs : s.card < Fintype.card V)
    (ne : s.Nonempty) : ∃ v ∈ s, (nbr F s v).card ≤ 2 := by
  classical
  by_contra! big
  let U := SimpleGraph.induce (s : Set V) F
  have sm : Fintype.card s < Fintype.card V := by simpa using hs
  apply h.2 U sm
  refine ⟨⟨⟨⟨ne.choose,ne.choose_spec⟩⟩, ?_⟩, ?_⟩
  · intro x
    have he : (nbr U Finset.univ x).image Subtype.val = nbr F s x.val := by
      ext y
      simp only [Finset.mem_image,memNbr,Finset.mem_univ,true_and,U,SimpleGraph.induce_adj]
      exact ⟨by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩, fun hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩⟩
    have a := big x.val x.property
    rw [← he, Finset.card_image_of_injective _ Subtype.val_injective] at a
    exact a
  · rintro ⟨k,hk,c⟩
    obtain ⟨hn,f,hi,ha⟩ := cycleCriterion.mp c
    exact bad ⟨k,hk,cycleCriterion.mpr
      ⟨hn,_,Subtype.val_injective.comp hi,fun i => SimpleGraph.induce_adj.mp (ha i)⟩⟩

theorem lowNeighbor (h : OrderMinimal G) (v : V) : ∃ x ∈ low G, G.Adj v x := by
  classical
  let s := Finset.univ.erase v
  have hsize : s.card + 1 = Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_erase_add_one (Finset.mem_univ _)
  have hn := (h.1.1.2 v).trans_lt (nbrSmall G _ _ (Finset.mem_univ _))
  rw [Finset.card_univ] at hn
  obtain ⟨x,hx,hd⟩ := smallerCore G h G h.1.2 s (by omega) (Finset.card_pos.mp (by omega))
  have e : nbr G Finset.univ x ⊆ insert v (nbr G s x) := by
    intro y hy
    simp only [memNbr,s,Finset.mem_insert,Finset.mem_erase] at hy ⊢
    tauto
  have a := (Finset.card_le_card e).trans (Finset.card_insert_le _ _)
  have b := h.1.1.2 x
  refine ⟨x,(memLow G x).mpr (by omega),?_⟩
  by_contra he
  have z : nbr G Finset.univ x ⊆ nbr G s x := by
    intro y hy
    have hy' := (memNbr _ _ _ _).mp hy
    exact (memNbr _ _ _ _).mpr ⟨Finset.mem_erase.mpr
      ⟨by rintro rfl; exact he hy'.2.symm,hy'.1⟩,hy'.2⟩
  have := Finset.card_le_card z
  omega

theorem twoHigh (h : OrderMinimal G) (v : V) (hv : v ∈ low G) :
    (nbr G (high G) v).card ≤ 2 := by
  classical
  obtain ⟨x,hx,he⟩ := lowNeighbor G h v
  have sub : nbr G (high G) v ⊂ nbr G Finset.univ v := by
    refine ⟨fun y hy => (memNbr _ _ _ _).mpr ⟨Finset.mem_univ _,((memNbr _ _ _ _).mp hy).2⟩, ?_⟩
    intro hsub
    have y := hsub ((memNbr G Finset.univ v x).mpr ⟨Finset.mem_univ _,he⟩)
    exact Finset.disjoint_left.mp (partitionDegrees G h.1.1).2 hx ((memNbr _ _ _ _).mp y).1
  have := Finset.card_lt_card sub
  rw [memLow] at hv
  omega

theorem incidence (h : EdgeMinimal G) : 4 * (high G).card ≤ volume G (low G) (high G) := by
  rw [exchange]
  apply volMin
  intro x hx
  rw [highNeighbors G h x hx]
  exact (memHigh G x).mp hx

theorem radiusBound (h : EdgeMinimal G) (r : ℕ)
    (hr : ∀ x ∈ low G, (nbr G (high G) x).card ≤ r) :
    4 * Fintype.card V ≤ (4+r) * (low G).card := by
  have a := (incidence G h).trans (volMax G _ _ r hr)
  rw [add_mul,← totalCount G h.1.1]
  omega

theorem fourSevenths (h : EdgeMinimal G) :
    4 * Fintype.card V ≤ 7 * (low G).card := by
  apply radiusBound G h 3
  intro x hx
  rw [← (memLow G x).mp hx]
  apply Finset.card_le_card
  intro y hy
  exact (memNbr _ _ _ _).mpr ⟨Finset.mem_univ _,((memNbr _ _ _ _).mp hy).2⟩

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.cutStrict
#print axioms ErdosGyarfasPowerOfTwoCycles.memHigh
#print axioms ErdosGyarfasPowerOfTwoCycles.memLow
#print axioms ErdosGyarfasPowerOfTwoCycles.partitionDegrees
#print axioms ErdosGyarfasPowerOfTwoCycles.totalCount
#print axioms ErdosGyarfasPowerOfTwoCycles.noFour
#print axioms ErdosGyarfasPowerOfTwoCycles.noEight
#print axioms ErdosGyarfasPowerOfTwoCycles.noSixteen
#print axioms ErdosGyarfasPowerOfTwoCycles.cutEdges
#print axioms ErdosGyarfasPowerOfTwoCycles.cutKeeps
#print axioms ErdosGyarfasPowerOfTwoCycles.independent
#print axioms ErdosGyarfasPowerOfTwoCycles.highNeighbors
#print axioms ErdosGyarfasPowerOfTwoCycles.lowExists
#print axioms ErdosGyarfasPowerOfTwoCycles.smallerCore
#print axioms ErdosGyarfasPowerOfTwoCycles.lowNeighbor
#print axioms ErdosGyarfasPowerOfTwoCycles.twoHigh
#print axioms ErdosGyarfasPowerOfTwoCycles.incidence
#print axioms ErdosGyarfasPowerOfTwoCycles.radiusBound
#print axioms ErdosGyarfasPowerOfTwoCycles.fourSevenths
