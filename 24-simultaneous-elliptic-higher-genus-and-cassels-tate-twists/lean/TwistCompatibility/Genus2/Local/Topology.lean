import Mathlib

namespace TwistCompatibility.Genus2.Local.Topology
open Finset
abbrev Side := Finset (Fin 6)
abbrev Cuts := Finset Side

/-- Orient each internal split towards the smaller side, breaking
ties by choosing the triple containing leaf zero. -/
def orient (s : Side) := if s.card < 3 ∨ (s.card = 3 ∧ 0 ∈ s) then s else sᶜ

def normalized (s : Side) : Prop := s.card = 2 ∨ (s.card = 3 ∧ 0 ∈ s)

theorem orientation (s : Side) (h₁ : 2 ≤ s.card) (h₂ : 2 ≤ sᶜ.card) :
    normalized (orient s) ∧ orient sᶜ = orient s := by
  have he : sᶜ.card = 6-s.card := by rw [card_compl,Fintype.card_fin]
  have hh : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hh with h|h|h <;> by_cases hz : 0 ∈ s <;>
    simp [normalized,orient,he,h,hz]

/-- Noncrossing is the split-system description of a reduced leaf tree. -/
def compatible (s t : Side) := s ⊆ t ∨ t ⊆ s ∨ Disjoint s t ∨ sᶜ ⊆ t

structure Tree (T : Cuts) : Prop where
  sides : ∀ s ∈ T, normalized s
  nested : ∀ s ∈ T, ∀ t ∈ T, compatible s t

variable {T : Cuts} {s t : Side}

theorem pair_cases (h : Tree T) (hs : s ∈ T) (ht : t ∈ T) (ha : s.card = 2) :
    s ⊆ t ∨ Disjoint s t := by
  have hb := h.sides t ht
  rcases h.nested s hs t ht with he|he|he|he
  · exact .inl he
  · exact .inl (eq_of_subset_of_card_le he (by unfold normalized at hb; omega)).symm.subset
  · exact .inr he
  · have hh := card_le_card he
    rw [card_compl,Fintype.card_fin] at hh
    unfold normalized at hb
    omega

theorem separated (h : Tree T) (hs : s ∈ T) (ht : t ∈ T) (ha : s.card = 2)
    (hb : t.card = 2) (hne : s ≠ t) : Disjoint s t := by
  exact (pair_cases h hs ht ha).resolve_left
    (fun he => hne (eq_of_subset_of_card_le he (by omega)))

theorem unique_triple (h : Tree T) (hs : s ∈ T) (ht : t ∈ T)
    (ha : s.card = 3) (hb : t.card = 3) : s = t := by
  have hz := ((h.sides s hs).resolve_left (by omega)).2
  have hw := ((h.sides t ht).resolve_left (by omega)).2
  rcases h.nested s hs t ht with he|he|he|he
  · exact eq_of_subset_of_card_le he (by omega)
  · exact (eq_of_subset_of_card_le he (by omega)).symm
  · exact (disjoint_left.mp he hz hw).elim
  · have hh : sᶜ = t := eq_of_subset_of_card_le he (by rw [card_compl,Fintype.card_fin]; omega)
    rw [← hh,mem_compl] at hw
    contradiction

def twigs (T : Cuts) (S : Side) := T.filter fun x => x.card = 2 ∧ x ⊆ S

theorem capacity (h : Tree T) (S : Side) : (twigs T S).card * 2 ≤ S.card := by
  have hd : Set.PairwiseDisjoint (twigs T S : Set Side) (id : Side → Side) := by
    intro a ha b hb hn
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp ha
    obtain ⟨h₃,h₄,_⟩ := mem_filter.mp hb
    exact separated h h₁ h₃ h₂ h₄ hn
  have hs : (twigs T S).biUnion id ⊆ S := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp ha).2.2 hi
  have hc := card_le_card hs
  rw [card_biUnion hd] at hc
  have he : ∑ a ∈ twigs T S, (id a).card = (twigs T S).card * 2 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ ha => (mem_filter.mp ha).2.1)
  exact he ▸ hc

theorem classification (h : Tree T) :
    ((∀ x ∈ T, x.card = 2) ∧ T.card ≤ 3) ∨
    ∃ A ∈ T, A.card = 3 ∧ (twigs T A).card ≤ 1 ∧ (twigs T Aᶜ).card ≤ 1 ∧
      T = insert A (twigs T A ∪ twigs T Aᶜ) := by
  by_cases hh : ∃ x ∈ T, x.card = 3
  · obtain ⟨A,hA,h₃⟩ := hh
    have hu := capacity h A
    have hv := capacity h Aᶜ
    rw [card_compl,Fintype.card_fin] at hv
    refine .inr ⟨A,hA,h₃,by omega,by omega,?_⟩
    ext x
    simp only [mem_insert,mem_union,twigs,mem_filter]
    constructor
    · intro hx
      rcases h.sides _ hx with he|he
      · right
        rcases pair_cases h hx hA he with hi|hi
        · exact .inl ⟨hx,he,hi⟩
        · exact .inr ⟨hx,he,fun _ hu => mem_compl.mpr (disjoint_left.mp hi hu)⟩
      exact .inl (unique_triple h hx hA he.1 h₃)
    · rintro (rfl|h'|h')
      · exact hA
      · exact h'.1
      · exact h'.1
  have hp : ∀ x ∈ T, x.card = 2 := fun x hx =>
    (h.sides x hx).resolve_right fun h => hh ⟨x,hx,h.1⟩
  have ht : twigs T univ = T := filter_true_of_mem fun x hx => ⟨hp x hx,subset_univ _⟩
  have he := capacity h univ
  rw [ht,card_univ,Fintype.card_fin] at he
  exact .inl ⟨hp,by omega⟩

end TwistCompatibility.Genus2.Local.Topology
