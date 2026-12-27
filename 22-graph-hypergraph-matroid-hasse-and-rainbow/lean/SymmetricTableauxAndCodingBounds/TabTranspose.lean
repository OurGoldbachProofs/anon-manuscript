module
public import SymmetricTableauxAndCodingBounds.TabDualRSK

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- The jth column length is the number of rows longer than j. -/
noncomputable def conjugate (a : Shape) : Shape :=
  fun j => height (fun i => a i - j)

variable {a b : Shape} {m n : ℕ}

lemma Valid.trim (ha : Valid a) (j : ℕ) : Valid (fun i => a i - j) :=
  ⟨fun _ _ h => Nat.sub_le_sub_right (ha.1 h) _,
    ⟨height a,by simp [ha.height_zero]⟩⟩

lemma Valid.lt_height (ha : Valid a) (i : ℕ) : i < height a ↔ 0 < a i := by
  constructor
  · intro h
    by_contra! hz
    have he : height a ≤ i := by
      unfold height
      rw [dite_eq_left ha.2]
      exact Nat.find_min' ha.2 (Nat.eq_zero_of_le_zero hz)
    exact h.not_ge he
  · intro h
    by_contra! hle
    exact h.ne' (ha.row_zero ha.height_zero hle)

lemma Valid.lt_conjugate (ha : Valid a) (i j : ℕ) :
    i < conjugate a j ↔ j < a i := by
  rw [conjugate,(ha.trim j).lt_height]
  omega

lemma Valid.conjugate (ha : Valid a) : Valid (conjugate a) := by
  constructor
  · intro i j h
    apply le_of_not_gt
    intro hi
    have u := (ha.lt_conjugate _ _).mp hi
    have v := (ha.lt_conjugate _ _).mpr (h.trans_lt u)
    exact v.false
  · refine ⟨a 0,?_⟩
    by_contra! h
    have hp := (ha.lt_conjugate 0 _).mp (Nat.pos_of_ne_zero h)
    exact hp.false

theorem conjugate_twice (ha : Valid a) : conjugate (conjugate a) = a := by
  funext i
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    exact (lt_irrefl _) ((ha.lt_conjugate _ _).mp ((ha.conjugate.lt_conjugate _ _).mp h))
  · intro h
    exact (lt_irrefl _) ((ha.conjugate.lt_conjugate _ _).mpr ((ha.lt_conjugate _ _).mpr h))

lemma conjugate_zero : conjugate 0 = 0 := by
  funext i
  apply Nat.eq_zero_of_le_zero
  exact le_of_not_gt fun h => Nat.not_lt_zero _ ((valid_zero.lt_conjugate _ _).mp h)

lemma rectangle_sum (ha : Valid a) {h w : ℕ} (hh : a h = 0) (hw : a 0 ≤ w) :
    size a = ∑ i ∈ range h, ∑ j ∈ range w, if j < a i then (1 : ℕ) else 0 := by
  rw [ha.size_eq hh]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show {j ∈ range w | j < a i} = range (a i) from ?_]
  · simp
  ext j
  simp only [mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨h.trans_le ((ha.1 (Nat.zero_le i)).trans hw),h⟩⟩

theorem size_conjugate (ha : Valid a) : size (conjugate a) = size a := by
  have hz : conjugate a (a 0) = 0 :=
    Nat.eq_zero_of_le_zero (le_of_not_gt fun h => ((ha.lt_conjugate _ _).mp h).false)
  have he : conjugate a 0 ≤ height a := by
    apply le_of_not_gt
    intro h
    have := (ha.lt_conjugate _ _).mp h
    rw [ha.height_zero] at this
    exact this.false
  rw [rectangle_sum ha.conjugate hz he, rectangle_sum ha ha.height_zero le_rfl, sum_comm]
  simp only [ha.lt_conjugate]

lemma conjugate_le (ha : Valid a) (hb : Valid b) (h : ∀ i, a i ≤ b i) (j : ℕ) :
    conjugate a j ≤ conjugate b j := by
  by_contra! hu
  exact (lt_irrefl _) ((hb.lt_conjugate _ _).mpr (((ha.lt_conjugate _ _).mp hu).trans_le (h _)))

lemma Vert.conjugate_strip (h : Vert a b) : Strip (conjugate a) (conjugate b) := by
  intro i
  refine ⟨conjugate_le h.1 h.2.1 (fun j => (h.2.2 j).1) i,?_⟩
  by_contra! he
  have u := (h.2.1.lt_conjugate _ _).mp he
  have v := h.2.2 (conjugate a i)
  exact (lt_irrefl _) ((h.1.lt_conjugate _ i).mpr (by omega))

lemma Strip.conjugate_vert (h : Strip a b) (ha : Valid a) :
    Vert (conjugate a) (conjugate b) := by
  have hb := h.valid ha
  refine ⟨ha.conjugate,hb.conjugate,fun i =>
    ⟨conjugate_le ha hb (fun j => (h j).1) i,?_⟩⟩
  by_contra! he
  have u := (hb.lt_conjugate _ _).mp he
  have v := h (conjugate a i)
  exact (lt_irrefl _) ((ha.lt_conjugate _ _).mpr (u.trans_le v.2))

noncomputable def verticalEquiv (ha : Valid a) (m : ℕ) :
    Vertical a m ≃ SSYT (conjugate a) m where
  toFun T := {
    step := fun i => conjugate (T.step i)
    start := by rw [T.start,conjugate_zero]
    grow := fun i => (T.grow i).conjugate_strip
    stop := fun i hi => by rw [T.stop _ hi] }
  invFun T := {
    step := fun i => conjugate (T.step i)
    start := by rw [T.start,conjugate_zero]
    grow := fun i => (T.grow i).conjugate_vert (T.valid i)
    stop := fun i hi => by rw [T.stop _ hi,conjugate_twice ha] }
  left_inv T := Vertical.ext fun i _ => conjugate_twice (T.valid i)
  right_inv T := SSYT.ext fun i _ => conjugate_twice (T.valid i)

theorem vertical_content (ha : Valid a) (T : Vertical a m) (i : Fin m) :
    ((verticalEquiv ha m) T).content i = T.content i := by
  change size (conjugate (T.step (i.val+1))) - size (conjugate (T.step i.val)) = _
  rw [size_conjugate (T.valid _), size_conjugate (T.valid _)]
  rfl

end SymmetricTableauxAndCodingBounds.Tableau
