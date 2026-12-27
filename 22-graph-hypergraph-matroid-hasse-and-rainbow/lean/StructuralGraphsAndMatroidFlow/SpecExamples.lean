module

public import StructuralGraphsAndMatroidFlow.SpecMoore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {d : ℕ}

lemma mooreShortCycles (h : G.IsSRGWith (Fintype.card V) d 0 1)
    {x : V} (w : G.Walk x x) (hc : w.IsCycle) : 5 ≤ w.length := by
  have hv {a b c : V} (ha : G.Adj a b) (hb : G.Adj b c) (hd : G.Adj c a) : False := by
    have hn := Fintype.card_eq_zero_iff.mp (h.of_adj _ _ ha)
    exact hn.false (⟨c, hd.symm, hb⟩ : G.commonNeighbors a b)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length] at hc
  cases w with
  | nil => simp at hc
  | @cons _ a _ ha p =>
    cases p with
    | nil => simp at hc
    | @cons _ b _ hb p =>
      cases p with
      | nil => simp at hc
      | @cons _ c _ hc' p =>
        cases p with
        | nil => exact (hv ha hb hc').elim
        | @cons _ e _ hd p =>
          cases p with
          | cons => simp
          | nil =>
            have hn : x ≠ b ∧ a ≠ c := by
              simp [Walk.isPath_def] at hc
              grind
            have hna : ¬ G.Adj x b := fun f => hv ha hb f.symm
            have he := Fintype.card_eq_one_iff.mp (h.of_not_adj hn.1 hna)
            obtain ⟨z, hz⟩ := he
            exact (hn.2 (congrArg Subtype.val
              ((hz ⟨a, ha, hb.symm⟩).trans (hz ⟨c, hd.symm, hc'⟩).symm))).elim

lemma mooreFive [Nontrivial V] (h : G.IsSRGWith (Fintype.card V) d 0 1)
    (ht : G ≠ ⊤) {x : V} (w : G.Walk x x) (hc : w.IsCycle) (hl : w.length = 5) :
    G.IsRegularOfDegree d ∧ G.diam = 2 ∧ G.girth = 5 := by
  have hna : ¬ G.IsAcyclic := fun hn => hn w hc
  obtain ⟨_, p, hp, he⟩ := exists_girth_eq_length.mpr hna
  refine ⟨h.regular, ?_, le_antisymm (hc.girth_le_length.trans_eq hl)
    (he.symm ▸ mooreShortCycles h p hp)⟩
  rw [diam, h.ediam_eq_two ht one_ne_zero]
  rfl

lemma verifyStrong (hd : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hc : ∀ x y, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card =
        if G.Adj x y then 0 else 1) : G.IsSRGWith (Fintype.card V) d 0 1 := by
  have hc' (x y : V) (he : x ≠ y) :
      Fintype.card (G.commonNeighbors x y) = if G.Adj x y then 0 else 1 := by
    rw [← hc x y he, ← Set.toFinset_card]
    congr 1
    ext
    simp [G.mem_commonNeighbors]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, hd]
  · intro x y e
    rw [hc' x y e.ne, ite_eq_left e]
  · intro x y he e
    rw [hc' x y he, ite_eq_right e]

theorem pentagonMoore :
    (cycleGraph 5).IsRegularOfDegree 2 ∧
    (cycleGraph 5).diam = 2 ∧ (cycleGraph 5).girth = 5 := by
  have hs : (cycleGraph 5).IsSRGWith (Fintype.card (Fin 5)) 2 0 1 :=
    verifyStrong (by decide +kernel) (by decide +kernel)
  have ht : cycleGraph 5 ≠ ⊤ := by
    intro eq
    have h : (cycleGraph 5).Adj 0 2 := by rw [eq]; decide
    exact (by decide : ¬ (cycleGraph 5).Adj 0 2) h
  let w : (cycleGraph 5).Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
      (.cons (v := 4) (by decide) (.cons (by decide) .nil))))
  exact mooreFive hs ht w (by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, Walk.isPath_def]) rfl

def petAdj (x y : Fin 5 × Bool) : Prop :=
  if x.2 = y.2 then x.1 - y.1 = (if x.2 then 2 else 1) ∨
    y.1 - x.1 = (if x.2 then 2 else 1)
  else x.1 = y.1

def petersen : SimpleGraph (Fin 5 × Bool) where
  Adj := petAdj
  symm := by
    constructor
    intro x y
    unfold petAdj
    by_cases h : x.2 = y.2
    · simp [h, or_comm]
    · simp [h, Ne.symm h, eq_comm]
  loopless := ⟨by intro x; cases h : x.2 <;> simp [petAdj, h]⟩

instance petDec : DecidableRel petersen.Adj :=
  fun x y => show Decidable (petAdj x y) from by unfold petAdj; infer_instance

set_option maxHeartbeats 1600000 in
theorem petersenMoore :
    petersen.IsRegularOfDegree 3 ∧ petersen.diam = 2 ∧ petersen.girth = 5 := by
  have hs : petersen.IsSRGWith (Fintype.card (Fin 5 × Bool)) 3 0 1 :=
    verifyStrong (by decide +kernel) (by decide +kernel)
  have ht : petersen ≠ ⊤ := by
    intro eq
    have h : petersen.Adj (0,false) (2,false) := by rw [eq]; decide
    exact (by decide : ¬ petersen.Adj (0,false) (2,false)) h
  let w : petersen.Walk (0,false) (0,false) :=
    .cons (v := (1,false)) (by decide) (.cons (v := (2,false)) (by decide)
      (.cons (v := (3,false)) (by decide) (.cons (v := (4,false)) (by decide)
        (.cons (by decide) .nil))))
  exact mooreFive hs ht w (by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, Walk.isPath_def]) rfl

end Spectral
end StructuralGraphsAndMatroidFlow
