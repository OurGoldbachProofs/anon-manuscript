module
public import SymmetricTableauxAndCodingBounds.TabSchensted

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {A F : ℕ → ℕ → ℕ} {i x y j : ℕ}

/-- At a given row layer the jumps in the cumulative lengths are
exactly the letters in that row. -/
lemma Layer.letters (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    F i j = ∑ z ∈ range j, if F i z < F i (z+1) then 1 else 0 := by
  induction j with
  | zero => simp [h.left]
  | succ j ih =>
    rw [sum_range_succ, ← ih]
    have := h.right i j
    have := h.rise_le s i j
    split <;> omega

/-- In one step the entering letter appears, and only a bumped letter
disappears. In particular a larger letter need not exist. -/
theorem Layer.letter_update (h : Layer A F) (s : Sparse A) (i j : ℕ) :
    Rise F (i+1) j ↔ 0 < A i j ∨ (Rise F i j ∧ ¬ 0 < shadow F i j) := by
  rw [h.rise_iff s, shadow_pos]
  tauto

/-- A nonempty outgoing carry is precisely the first larger letter
in the old row. If the set is empty, insertion simply appends. -/
theorem Layer.bump_first (h : Layer A F) (s : Sparse A) (hx : 0 < A i x) :
    0 < shadow F i y ↔ IsLeast {z | x < z ∧ Rise F i z} y := by
  constructor
  · intro hy
    obtain ⟨r,d⟩ := shadow_pos.mp hy
    obtain ⟨p,hp,ha⟩ := h.drop_source d
    obtain rfl := s.2.1 i _ _ hx ha
    refine ⟨⟨hp,r⟩,?_⟩
    rintro z ⟨hz,rz⟩
    exact le_of_not_gt fun hzy => (h.drop_back s hx d hz hzy.le).2 hzy rz
  · intro least
    refine shadow_pos.mpr ⟨least.1.2,?_⟩
    have aux (p : ℕ) (hx' : x < p) (hp : p ≤ y) : Drop F i p := by
      induction p, hx' using Nat.le_induction with
      | base => exact (h.drop_iff s _ _).mpr (Or.inl hx)
      | succ p hxp ih =>
        exact (h.drop_iff s _ _).mpr (Or.inr ⟨ih (by omega),
          fun r => (Nat.not_succ_le_self p) (hp.trans (least.2 ⟨hxp,r⟩))⟩)
    exact aux _ least.1.1 le_rfl

/-- Conversely, when a letter comes back up from the lower row,
reverse bumping picks the last strictly smaller letter in the new row. -/
theorem Layer.reverse_last (h : Layer A F) (s : Sparse A) (hy : 0 < shadow F i y) :
    0 < A i x ↔ IsGreatest {z | z < y ∧ Rise F (i+1) z} x := by
  have forward (u : ℕ) (hu : 0 < A i u) :
      IsGreatest {z | z < y ∧ Rise F (i+1) z} u := by
    have least := (h.bump_first s hu).mp hy
    refine ⟨⟨least.1.1,(h.rise_iff s _ _).mpr (Or.inl hu)⟩,?_⟩
    rintro z ⟨hz,rz⟩
    rcases (h.rise_iff s _ _).mp rz with h₁ | h₂
    · exact (s.2.1 _ _ _ h₁ hu).le
    · exact le_of_not_gt fun huz => hz.not_ge (least.2 ⟨huz,h₂.1⟩)
  refine ⟨forward x,?_⟩
  intro hx
  obtain ⟨u,_,hu⟩ := h.drop_source (shadow_pos.mp hy).2
  exact (hx.unique (forward u hu)).symm ▸ hu

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- The contents of row l after i insertions of a permutation. -/
def rowHas (l i x : ℕ) := Rise (layerRow (dots σ) l) i x

/-- The first letter to enter a new tableau is the letter of the
permutation at that position. -/
theorem row_entry (i : Fin n) (x : ℕ) :
    0 < source (dots σ) 0 i x ↔ (σ i).val = x := by
  rw [source, dots_iff]
  constructor
  · rintro ⟨p,h,hp⟩
    rw [← Fin.ext h]
    exact hp
  · exact fun e => ⟨i,rfl,e⟩

theorem row_bumping (l : ℕ) (hx : 0 < source (dots σ) l i x) :
    0 < source (dots σ) (l+1) i y ↔ IsLeast {z | x < z ∧ rowHas σ l i z} y :=
  (layer_rule _ l).bump_first (source_sparse (dots_sparse σ) l) hx

theorem reverse_bumping (l : ℕ) (hy : 0 < source (dots σ) (l+1) i y) :
    0 < source (dots σ) l i x ↔ IsGreatest {z | z < y ∧ rowHas σ l (i+1) z} x :=
  (layer_rule _ l).reverse_last (source_sparse (dots_sparse σ) l) hy

theorem row_update (l i j : ℕ) :
    rowHas σ l (i+1) j ↔ 0 < source (dots σ) l i j ∨
      (rowHas σ l i j ∧ ¬ 0 < source (dots σ) (l+1) i j) :=
  (layer_rule _ l).letter_update (source_sparse (dots_sparse σ) l) i j

theorem insertion_tableau (l : ℕ) (j : Fin n) :
    rowHas σ l n j ↔ (rs n σ).2.1.val.step j l < (rs n σ).2.1.val.step (j.val+1) l := by
  change rowHas σ l n j ↔ (insert (permMatrix σ)).2.1.step j l <
    (insert (permMatrix σ)).2.1.step (j.val+1) l
  rw [insert_P _ j.isLt.le,insert_P _ j.isLt]
  rfl

end SymmetricTableauxAndCodingBounds.Tableau
