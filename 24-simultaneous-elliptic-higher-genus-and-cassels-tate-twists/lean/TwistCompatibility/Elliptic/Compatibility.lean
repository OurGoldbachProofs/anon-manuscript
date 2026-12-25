import Mathlib

namespace TwistCompatibility.Elliptic

abbrev Label := Fin 8
abbrev Bit := ZMod 2

section Gluing
variable {ι P : Type} (places : ι → Set P)

def Shared : Set P := {p | ∃ i j, i ≠ j ∧ p ∈ places i ∧ p ∈ places j}

def labels (score : ∀ i, Label → (↥(places i) → Bit) → ℕ)
    (i : ι) (r : ℕ) (a : P → Bit) : Set Label :=
  {l | ∃ z, (∀ p : ↥(places i), p.val ∈ Shared places → z p = a p.val) ∧ score i l z = r}

/-- Shared places have a single assignment. Other coordinates are glued by
choosing their unique owner. There are no finiteness or nonemptiness conditions. -/
theorem compatible_iff (score : ∀ i, Label → (↥(places i) → Bit) → ℕ) (r : ι → ℕ) :
    (∃ l, ∃ z : P → Bit, ∀ i, score i l (fun p => z p.val) = r i) ↔
    ∃ a, (⋂ i, labels places score i (r i) a).Nonempty := by
  classical
  constructor
  · rintro ⟨l,z,h⟩
    exact ⟨z,l,Set.mem_iInter.mpr fun i => ⟨_,fun _ _ => rfl,h i⟩⟩
  rintro ⟨a,l,hl⟩
  have hz := Set.mem_iInter.mp hl
  simp only [labels, Set.mem_ofPred_eq] at hz
  choose v hv hs using hz
  have ext (p : P) : ∃ b : Bit, ∀ i (hp : p ∈ places i), b = v i ⟨p,hp⟩ := by
    by_cases h : p ∈ Shared places
    · exact ⟨a p,fun i hp => (hv i ⟨p,hp⟩ h).symm⟩
    by_cases h' : ∃ i, p ∈ places i
    · obtain ⟨i,hi⟩ := h'
      refine ⟨v i ⟨p,hi⟩,?_⟩
      intro j hj
      have e : i = j := by
        by_contra ne
        exact h ⟨i,j,ne,hi,hj⟩
      subst j
      rfl
    exact ⟨a p,fun i hp => (h' ⟨i,hp⟩).elim⟩
  choose z h using ext
  refine ⟨l,z,fun i => ?_⟩
  rw [show (fun p : ↥(places i) => z p.val) = v i from funext fun p => h _ _ p.property]
  exact hs i

theorem compatible_disjoint (h : Pairwise (Function.onFun Disjoint places))
    (score : ∀ i, Label → (↥(places i) → Bit) → ℕ) (r : ι → ℕ)
    (l : Label) (hl : ∀ i, ∃ z, score i l z = r i) :
    ∃ z : P → Bit, ∀ i, score i l (fun p => z p.val) = r i := by
  classical
  choose v hv using hl
  have aux (p : P) : ∃ b : Bit, ∀ i (hp : p ∈ places i), b = v i ⟨p,hp⟩ := by
    by_cases h' : ∃ i, p ∈ places i
    · obtain ⟨i,hi⟩ := h'
      refine ⟨v i ⟨p,hi⟩,?_⟩
      intro j hj
      have e : i = j := by
        by_contra ne
        exact Set.disjoint_left.mp (h ne) hi hj
      subst j
      rfl
    exact ⟨0,fun i hp => (h' ⟨i,hp⟩).elim⟩
  choose z hz using aux
  refine ⟨z,fun i => ?_⟩
  rw [show (fun p : ↥(places i) => z p.val) = v i from funext fun p => hz _ _ p.property]
  exact hv i
end Gluing

/-- Labels whose signed unit is 3 or 5 modulo eight. -/
def middle : Finset Label := {1,2,5,6}

def Large (M : Finset Label) := 5 ≤ M.card ∧ (M.card = 5 → middle ⊆ M)

theorem intersect_bound (A B : Finset Label) :
    A.card + B.card ≤ 8 + (A ∩ B).card := by
  have h := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at h
  rw [← Finset.card_union_add_card_inter]
  omega

theorem two_curves {A B : Finset Label} (ha : 5 ≤ A.card) (hb : 5 ≤ B.card) :
    2 ≤ (A ∩ B).card := by
  have := intersect_bound A B
  omega

theorem three_curves {A B C : Finset Label} (ha : Large A) (hb : Large B) (hc : Large C) :
    (A ∩ B ∩ C).Nonempty := by
  have common {X Y : Finset Label} (hx : Large X) (hy : Large Y) :
      4 ≤ (X ∩ Y).card ∨ 11 ≤ X.card + Y.card := by
    rcases hx with ⟨a,b⟩
    rcases hy with ⟨c,d⟩
    by_cases h : X.card = 5 ∧ Y.card = 5
    · left
      exact le_trans (show 4 ≤ middle.card by decide)
        (Finset.card_le_card (Finset.subset_inter (b h.1) (d h.2)))
    right
    omega
  have a := common ha hb
  have b := common ha hc
  have c := common hb hc
  have d := intersect_bound (A ∩ B) C
  have e := intersect_bound (A ∩ C) B
  have f := intersect_bound (B ∩ C) A
  rw [Finset.inter_right_comm] at e
  rw [Finset.inter_comm _ A, ← Finset.inter_assoc] at f
  have g := intersect_bound A B
  have h := intersect_bound A C
  have i := intersect_bound B C
  rw [← Finset.card_pos]
  unfold Large at *
  omega

end TwistCompatibility.Elliptic
