import GaloisEmbeddingAndMassey.DwyerCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Cohomology Finset

variable {n : ℕ} {G R : Type*} [TopologicalSpace G] [CommRing R]

/-- A cochain array on a linearly ordered subset of the vertices. -/
abbrev Array1 (G R : Type*) [TopologicalSpace G] (n : ℕ) := Idx n → Idx n → C1 G R

def gap (s : Finset (Idx n)) (a b : Idx n) := s.filter (fun k => a < k ∧ k < b)

def cell (s : Finset (Idx n)) (l r a b : Idx n) : Prop :=
  a ∈ s ∧ b ∈ s ∧ l ≤ a ∧ a < b ∧ b ≤ r

def score (a b : Idx n) : ℕ := (b.val - a.val) * (n+2) + a.val

variable {s : Finset (Idx n)} {l r a b i j k : Idx n}

theorem inside (hk : k ∈ gap s a b) : k ∈ s ∧ a < k ∧ k < b := mem_filter.mp hk

theorem shorter (h : i.val - j.val < a.val - b.val) : score j i < score b a := by
  have e := Nat.mul_le_mul_right (n+2) h
  rw [Nat.succ_mul] at e
  unfold score
  unfold Idx at *; omega

theorem same_score (h : score i j = score a b) (hij : i < j) (hab : a < b) :
    i = a ∧ j = b := by
  have e : j.val - i.val = b.val - a.val := by
    rcases lt_trichotomy (j.val - i.val) (b.val - a.val) with u|u|u
    · exact ((shorter u).ne h).elim
    · exact u
    · exact ((shorter u).ne' h).elim
  unfold score at h
  rw [e] at h
  unfold Idx at *; omega

theorem cell.parts (h : cell s l r a b) (hk : k ∈ gap s a b) :
    cell s l r a k ∧ cell s l r k b := by
  obtain ⟨ha,hb,la,ab,br⟩ := h
  obtain ⟨hk,ak,kb⟩ := inside hk
  exact ⟨⟨ha,hk,la,ak,kb.le.trans br⟩,⟨hk,hb,la.trans ak.le,kb,br⟩⟩

theorem cell.nested (h : cell s l r a b) (e : cell s a b i j) : cell s l r i j :=
  ⟨e.1,e.2.1,h.2.2.1.trans e.2.2.1,e.2.2.2.1,e.2.2.2.2.trans h.2.2.2.2⟩

theorem cell.score_le (h : cell s l r a b) : score a b ≤ score l r := by
  obtain ⟨_,_,la,ab,br⟩ := h
  by_cases e : a = l ∧ b = r
  · rw [e.1,e.2]
  · exact (shorter (by unfold Idx at *; omega : b.val - a.val < r.val - l.val)).le

theorem cell.score_lt (h : cell s l r a b) (p : ¬(a = l ∧ b = r)) :
    score a b < score l r := by
  obtain ⟨_,_,la,ab,br⟩ := h
  exact shorter (by unfold Idx at *; omega)

theorem cell.gap_le (h : cell s l r a b) : gap s a b ⊆ gap s l r := by
  intro k hk
  obtain ⟨ks,ak,kb⟩ := inside hk
  exact mem_filter.mpr ⟨ks,h.2.2.1.trans_lt ak,kb.trans_le h.2.2.2.2⟩

def value (s : Finset (Idx n)) (A : Array1 G R n) (i j : Idx n) : C2 G R :=
  ∑ k ∈ gap s i j, cup (A i k) (A k j)

def SameEdges (s : Finset (Idx n)) (l r : Idx n) (A B : Array1 G R n) : Prop :=
  ∀ a b, cell s l r a b → gap s a b = ∅ → A a b = B a b

theorem value_congr {A B : Array1 G R n} (c : cell s l r i j)
    (h : ∀ a b, cell s l r a b → score a b < score i j → A a b = B a b) :
    value s A i j = value s B i j := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨_,ik,kj⟩ := inside hk
  rw [h i k (c.parts hk).1 (shorter (by unfold Idx at *; omega)), h k j (c.parts hk).2 (shorter (by unfold Idx at *; omega))]

variable [Group G] [ContinuousMul G]

def law (s : Finset (Idx n)) (A : Array1 G R n) (i j : Idx n) : Prop :=
  δ (A i j) = value s A i j

def Proper (s : Finset (Idx n)) (l r : Idx n) (A : Array1 G R n) : Prop :=
  ∀ a b, cell s l r a b → ¬(a = l ∧ b = r) → law s A a b

/-- For every defined product of order strictly below m + 1, zero belongs to the set. -/
def Vanishing (G R : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G] [CommRing R]
    (n m : ℕ) : Prop :=
  ∀ (s : Finset (Idx n)) (l r : Idx n), cell s l r l r → (gap s l r).card < m →
    ∀ A : Array1 G R n, Proper s l r A →
      ∃ B, Proper s l r B ∧ SameEdges s l r A B ∧ Exact (value s B l r)

/-- Stronger assertion that every value of every such product is zero. -/
def AllZero (G R : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G] [CommRing R]
    (n m : ℕ) : Prop :=
  ∀ (s : Finset (Idx n)) (l r : Idx n), cell s l r l r → (gap s l r).card < m →
    ∀ A : Array1 G R n, Proper s l r A → Exact (value s A l r)

theorem extend {m : ℕ} (zero : AllZero G R n m) (size : (gap s l r).card < m)
    (P : Idx n → Idx n → Prop) (down : ∀ i j k, k ∈ gap s i j → P i j → P i k ∧ P k j)
    (A : Array1 G R n) (start : ∀ i j, cell s l r i j → P i j → law s A i j) :
    ∃ B, (∀ i j, cell s l r i j → P i j → B i j = A i j) ∧
      (∀ i j, cell s l r i j → law s B i j) := by
  classical
  suffices step : ∀ t : ℕ, ∃ B : Array1 G R n,
      (∀ i j, cell s l r i j → P i j → B i j = A i j) ∧
      (∀ i j, cell s l r i j → P i j ∨ score i j < t → law s B i j) by
    obtain ⟨B,fit,full⟩ := step (score l r + 1)
    exact ⟨B,fit,fun i j c => full i j c (.inr (Nat.lt_succ_of_le c.score_le))⟩
  intro t
  induction t with
  | zero => exact ⟨A,fun _ _ _ _ => rfl,fun i j c h => start i j c (by simpa using h)⟩
  | succ t ih =>
    obtain ⟨B,fit,full⟩ := ih
    have changeAt (i j : Idx n) :
        ∃ f : C1 G R, (P i j ∨ score i j < t → f = B i j) ∧
          (cell s l r i j → score i j = t → δ f = value s B i j) := by
      by_cases e : P i j ∨ score i j < t
      · exact ⟨B i j,fun _ => rfl,fun c _ => full i j c e⟩
      by_cases h : cell s l r i j ∧ score i j = t
      · obtain ⟨c,st⟩ := h
        have proper : Proper s i j B := by
          intro a b d p
          exact full a b (c.nested d) (.inr (st ▸ d.score_lt p))
        obtain ⟨f,hf⟩ := zero s i j
          ⟨c.1,c.2.1,le_rfl,c.2.2.2.1,le_rfl⟩
          ((card_le_card c.gap_le).trans_lt size) B proper
        exact ⟨f,fun x => (e x).elim,fun _ _ => hf⟩
      · exact ⟨B i j,fun _ => rfl,fun c st => (h ⟨c,st⟩).elim⟩
    choose C ec hc using changeAt
    refine ⟨C,fun i j c p => (ec i j (.inl p)).trans (fit i j c p),?_⟩
    intro i j c e
    unfold law
    have keep (k : Idx n) (hk : k ∈ gap s i j) :
        C i k = B i k ∧ C k j = B k j := by
      rcases e with p|t'
      · obtain ⟨u,v⟩ := down i j k hk p
        exact ⟨ec i k (.inl u),ec k j (.inl v)⟩
      · obtain ⟨_,ik,kj⟩ := inside hk
        have lt := Nat.le_of_lt_succ t'
        exact ⟨ec i k (.inr ((shorter (by unfold Idx at *; omega)).trans_le lt)),
          ec k j (.inr ((shorter (by unfold Idx at *; omega)).trans_le lt))⟩
    have val : value s C i j = value s B i j := by
      apply sum_congr rfl
      intro k hk
      rw [(keep k hk).1,(keep k hk).2]
    rw [val]
    by_cases e' : score i j = t
    · exact hc i j c e'
    have old : P i j ∨ score i j < t := e.imp_right fun el => lt_of_le_of_ne (Nat.le_of_lt_succ el) e'
    rw [ec i j old]
    exact full i j c old

end Massey
end GaloisEmbeddingAndMassey
