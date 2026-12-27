module
public import SymmetricTableauxAndCodingBounds.TabRS

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- A board has at most one nonzero cell per row and column, of value one. -/
def Sparse (A : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, A i j ≤ 1) ∧
  (∀ i j k, 0 < A i j → 0 < A i k → j = k) ∧
  (∀ j i k, 0 < A i j → 0 < A k j → i = k)

def Window (A : ℕ → ℕ → ℕ) (m n : ℕ) : Prop :=
  ∀ i j, 0 < A i j → i < m ∧ j < n

def shadow (F : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  min (F i (j+1)) (F (i+1) j) - F i j

/-- A single layer of the row insertion recurrence. -/
structure Layer (A F : ℕ → ℕ → ℕ) : Prop where
  top : ∀ j, F 0 j = 0
  left : ∀ i, F i 0 = 0
  rule : ∀ i j, F (i+1) (j+1) = max (F i (j+1)) (F (i+1) j) + A i j

variable {A F : ℕ → ℕ → ℕ} {i j k x y : ℕ}

def Rise (F : ℕ → ℕ → ℕ) (i j : ℕ) : Prop := F i j < F i (j+1)

def Drop (F : ℕ → ℕ → ℕ) (i j : ℕ) : Prop := F i j < F (i+1) j

lemma shadow_pos : 0 < shadow F i j ↔ Rise F i j ∧ Drop F i j := by
  unfold shadow Rise Drop
  omega

lemma Layer.right (h : Layer A F) (i j : ℕ) : F i j ≤ F i (j+1) := by
  cases i with
  | zero => simp [h.top]
  | succ i => rw [h.rule]; omega

lemma Layer.down (h : Layer A F) (i j : ℕ) : F i j ≤ F (i+1) j := by
  cases j with
  | zero => simp [h.left]
  | succ j => rw [h.rule]; omega

lemma Layer.mono (h : Layer A F) (hi : i ≤ x) (hj : j ≤ y) : F i j ≤ F x y :=
  (monotone_nat_of_le_succ (f := fun z => F z j) (fun z => h.down z j) hi).trans
    (monotone_nat_of_le_succ (h.right x) hj)

lemma Layer.rise_source (h : Layer A F) (u : Rise F i j) : ∃ p < i, 0 < A p j := by
  unfold Rise at *
  induction i with
  | zero => simp [h.top] at u
  | succ i ih =>
    by_cases hx : 0 < A i j
    · exact ⟨i, Nat.lt_succ_self i, hx⟩
    rw [h.rule] at u
    have := h.down i j
    obtain ⟨p,hp,ha⟩ := ih (by omega)
    exact ⟨p, by omega, ha⟩

lemma Layer.drop_source (h : Layer A F) (u : Drop F i j) : ∃ p < j, 0 < A i p := by
  unfold Drop at *
  induction j with
  | zero => simp [h.left] at u
  | succ j ih =>
    by_cases hx : 0 < A i j
    · exact ⟨j, Nat.lt_succ_self j, hx⟩
    rw [h.rule] at u
    have := h.right i j
    obtain ⟨p,hp,ha⟩ := ih (by omega)
    exact ⟨p, by omega, ha⟩

lemma Layer.flat (h : Layer A F) (s : Sparse A) (ha : 0 < A i j) :
    F i (j+1) = F i j ∧ F (i+1) j = F i j ∧ F (i+1) (j+1) = F i j + 1 := by
  have h₁ : ¬Rise F i j := by
    intro r
    obtain ⟨p,hp,hh⟩ := h.rise_source r
    exact hp.ne (s.2.2 _ _ _ hh ha)
  have h₂ : ¬Drop F i j := by
    intro r
    obtain ⟨p,hp,hh⟩ := h.drop_source r
    exact hp.ne (s.2.1 _ _ _ hh ha)
  unfold Rise at h₁
  unfold Drop at h₂
  have := h.right i j
  have := h.down i j
  have := s.1 i j
  rw [h.rule]
  omega

lemma Layer.rise_le (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    F i (j+1) ≤ F i j + 1 := by
  induction i with
  | zero => simp [h.top]
  | succ i ih =>
    by_cases ha : 0 < A i j
    · have := h.flat s ha
      omega
    rw [h.rule]
    have := h.down i j
    omega

lemma Layer.drop_le (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    F (i+1) j ≤ F i j + 1 := by
  induction j with
  | zero => simp [h.left]
  | succ j ih =>
    by_cases ha : 0 < A i j
    · have := h.flat s ha
      omega
    rw [h.rule]
    have := h.right i j
    omega

lemma Layer.rise_iff (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    Rise F (i+1) j ↔ 0 < A i j ∨ (Rise F i j ∧ ¬ Drop F i j) := by
  unfold Rise Drop
  rw [h.rule]
  have := h.rise_le s i j
  have := h.down i j
  omega

lemma Layer.drop_iff (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    Drop F i (j+1) ↔ 0 < A i j ∨ (Drop F i j ∧ ¬ Rise F i j) := by
  unfold Rise Drop
  rw [h.rule]
  have := h.drop_le s i j
  have := h.right i j
  omega

lemma Layer.rise_back (h : Layer A F) (s : Sparse A) (ha : 0 < A i j)
    (hr : Rise F x j) (hi : i < y) (hx : y ≤ x) : Rise F y j ∧ (y < x → ¬ Drop F y j) := by
  induction hx using Nat.decreasingInduction with
  | self => exact ⟨hr, fun he => (he.false).elim⟩
  | of_succ y hy ih =>
    have r := (h.rise_iff s y j).mp (ih (by omega)).1
    exact ⟨(r.resolve_left fun hp => hi.ne (s.2.2 _ _ _ ha hp)).1,
      fun _ => (r.resolve_left fun hp => hi.ne (s.2.2 _ _ _ ha hp)).2⟩

lemma Layer.drop_back (h : Layer A F) (s : Sparse A) (ha : 0 < A i j)
    (hr : Drop F i x) (hi : j < y) (hx : y ≤ x) : Drop F i y ∧ (y < x → ¬ Rise F i y) := by
  induction hx using Nat.decreasingInduction with
  | self => exact ⟨hr, fun he => (he.false).elim⟩
  | of_succ y hy ih =>
    have r := (h.drop_iff s i y).mp (ih (by omega)).1
    exact ⟨(r.resolve_left fun hp => hi.ne (s.2.1 _ _ _ ha hp)).1,
      fun _ => (r.resolve_left fun hp => hi.ne (s.2.1 _ _ _ ha hp)).2⟩

lemma Layer.shadow_row (h : Layer A F) (s : Sparse A)
    (hx : 0 < shadow F i x) (hy : 0 < shadow F i y) : ¬ x < y := by
  obtain ⟨r,d⟩ := shadow_pos.mp hx
  obtain ⟨p,hp,ha⟩ := h.drop_source d
  intro hxy
  exact (h.drop_back s ha (shadow_pos.mp hy).2 hp hxy.le).2 hxy r

lemma Layer.shadow_col (h : Layer A F) (s : Sparse A)
    (hx : 0 < shadow F x j) (hy : 0 < shadow F y j) : ¬ x < y := by
  obtain ⟨r,d⟩ := shadow_pos.mp hx
  obtain ⟨p,hp,ha⟩ := h.rise_source r
  intro hxy
  exact (h.rise_back s ha (shadow_pos.mp hy).1 hp hxy.le).2 hxy d

theorem Layer.sparse (h : Layer A F) (s : Sparse A) : Sparse (shadow F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    unfold shadow
    have := h.rise_le s p q
    omega
  · exact fun _ _ _ u v => le_antisymm (le_of_not_gt (h.shadow_row s v u))
      (le_of_not_gt (h.shadow_row s u v))
  · exact fun _ _ _ u v => le_antisymm (le_of_not_gt (h.shadow_col s v u))
      (le_of_not_gt (h.shadow_col s u v))

theorem Layer.window (h : Layer A F) {m n : ℕ} (w : Window A m n) :
    Window (shadow F) m n := by
  intro p q hu
  obtain ⟨r,d⟩ := shadow_pos.mp hu
  obtain ⟨i,_,ha⟩ := h.rise_source r
  obtain ⟨j,_,hb⟩ := h.drop_source d
  exact ⟨(w p j hb).1,(w i q ha).2⟩

end SymmetricTableauxAndCodingBounds.Tableau
