import AlgebraicLifting.Intersection.EdgeSupport

/-! # Ordering the slope fan without choosing a cyclic vertex list

All slopes of chords of the generating set form a finite refinement
of the upper fan. Consecutive faces of this refinement meet at the
same vertex. An extra slope inserts a chord of zero length. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

def Adjacent (S : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ t ∈ S, a < t → b ≤ t

/-- Compose neighboring pieces from left to right (decreasing slope). -/
theorem stitch {α : Type*} (l r : ℝ → α) (D : α → α → ℝ → Prop) (w : ℝ → ℝ)
    (atom : ∀ s, D (l s) (r s) (w s))
    (join : ∀ {p q u x y}, D p q x → D q u y → D p u (x+y))
    (S : Finset ℝ) (hn : S.Nonempty)
    (hadj : ∀ a b, Adjacent S a b → l a = r b) :
    D (l (S.max' hn)) (r (S.min' hn)) (∑ s ∈ S, w s) := by
  induction S using Finset.induction_on_min with
  | empty => simp at hn
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      simpa using atom a
    have hnot : a ∉ S := fun hm => (ha a hm).false
    have hlink : l a = r (S.min' h) := by
      refine hadj _ _ ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem (S.min'_mem h),
        ha _ (S.min'_mem h), ?_⟩
      intro t ht hat
      exact S.min'_le _ ((Finset.mem_insert.mp ht).resolve_left hat.ne')
    have htail := ih h (fun b c hbc => by
      refine hadj _ _ ⟨Finset.mem_insert_of_mem hbc.1, Finset.mem_insert_of_mem hbc.2.1,
        hbc.2.2.1, ?_⟩
      intro t ht hbt
      exact hbc.2.2.2 _ ((Finset.mem_insert.mp ht).resolve_left
        (ne_of_gt ((ha b hbc.1).trans hbt))) hbt)
    rw [Finset.max'_insert a S h, Finset.min'_insert a S h,
      max_eq_right (ha _ (S.max'_mem h)).le, min_eq_left (ha _ (S.min'_mem h)).le,
      Finset.sum_insert hnot, add_comm]
    rw [← hlink] at htail
    exact join htail (atom a)

namespace Polygon
def incline (p q : ℤ × ℤ) : ℝ := ((q.2 : ℝ) - p.2) / ((q.1 : ℝ) - p.1)

def slopes (P : Polygon) : Finset ℝ :=
  (P.pts ×ˢ P.pts).image (fun z => incline z.1 z.2)

theorem incline_mem (P : Polygon) {p q : ℤ × ℤ} (hp : p ∈ P.pts) (hq : q ∈ P.pts) :
    incline p q ∈ P.slopes :=
  Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, rfl⟩

theorem slopes_ne (P : Polygon) : P.slopes.Nonempty := by
  obtain ⟨p, hp⟩ := P.ne
  exact ⟨_, P.incline_mem hp hp⟩

theorem incline_lt {p q : ℤ × ℤ} {s : ℝ} (h : p.1 < q.1) :
    incline p q < s ↔ score s q < score s p := by
  rw [incline, div_lt_iff₀ (sub_pos.mpr (Int.cast_lt.mpr h)), score, score]
  constructor <;> intro h' <;> linarith

theorem lt_incline {p q : ℤ × ℤ} {s : ℝ} (h : p.1 < q.1) :
    s < incline p q ↔ score s p < score s q := by
  rw [incline, lt_div_iff₀ (sub_pos.mpr (Int.cast_lt.mpr h)), score, score]
  constructor <;> intro h' <;> linarith

theorem strict_left (P : Polygon) {p : ℤ × ℤ} {s : ℝ} (hp : p ∈ P.pts)
    (h : p.1 < (P.left s).1) : score s p < score s (P.left s) :=
  (P.score_le s hp).lt_of_ne (fun he => h.not_ge (P.left_le s hp he))

theorem strict_right (P : Polygon) {q : ℤ × ℤ} {s : ℝ} (hq : q ∈ P.pts)
    (h : (P.right s).1 < q.1) : score s q < score s (P.right s) :=
  ((P.score_le s hq).trans_eq (P.score_right s).symm).lt_of_ne (fun he =>
    h.not_ge (P.le_right s hq (he.trans (P.score_right s))))

variable {S : Finset ℝ} {a b : ℝ}

theorem meeting (P : Polygon) (hP : P.slopes ⊆ S) (h : Adjacent S a b) :
    P.left a = P.right b := by
  have ha : score a (P.right b) ≤ score a (P.left a) := P.score_le a (P.right_mem b)
  have hb : score b (P.left a) ≤ score b (P.right b) :=
    (P.score_le b (P.left_mem a)).trans_eq (P.score_right b).symm
  rcases lt_trichotomy (P.left a).1 (P.right b).1 with hx|hx|hx
  · have hac := le_of_not_gt (fun hc => ((lt_incline hx).mp hc).not_ge ha)
    have hcb := le_of_not_gt (fun hc => ((incline_lt hx).mp hc).not_ge hb)
    exact False.elim (h.2.2.1.not_ge (hcb.trans hac))
  · refine eq_of_score (s := a) ?_ hx
    simp only [score, hx, sub_le_sub_iff_right, Int.cast_le] at ha hb
    rw [score, score, hx, le_antisymm hb ha]
  · have hac := (lt_incline hx).mpr (P.strict_left (P.right_mem b) hx)
    have hcb := (incline_lt hx).mpr (P.strict_right (P.left_mem a) hx)
    exact False.elim (hcb.not_ge (h.2.2.2 _
      (hP (P.incline_mem (P.right_mem b) (P.left_mem a))) hac))

theorem zero_chord (P : Polygon) {s : ℝ} (hs : s ∉ P.slopes) :
    P.left s = P.right s := by
  rcases (P.ordered s).eq_or_lt with he|hl
  · exact eq_of_score (P.score_right s).symm he
  have he : incline (P.left s) (P.right s) = s :=
    le_antisymm (le_of_not_gt (fun h => ((lt_incline hl).mp h).ne (P.score_right s).symm))
      (le_of_not_gt (fun h => ((incline_lt hl).mp h).ne (P.score_right s)))
  exact False.elim (hs (he ▸ P.incline_mem (P.left_mem s) (P.right_mem s)))

theorem least_x (P : Polygon) (hP : P.slopes ⊆ S) (hn : S.Nonempty)
    {p : ℤ × ℤ} (hp : p ∈ P.pts) : (P.left (S.max' hn)).1 ≤ p.1 := by
  by_contra! hx
  have ha := (lt_incline hx).mpr (P.strict_left hp hx)
  exact ha.not_ge (S.le_max' _ (hP (P.incline_mem hp (P.left_mem _))))

theorem greatest_x (P : Polygon) (hP : P.slopes ⊆ S) (hn : S.Nonempty)
    {p : ℤ × ℤ} (hp : p ∈ P.pts) : p.1 ≤ (P.right (S.min' hn)).1 := by
  by_contra! hx
  have ha := (incline_lt hx).mpr (P.strict_right hp hx)
  exact ha.not_ge (S.min'_le _ (hP (P.incline_mem (P.right_mem _) hp)))

def xmin (P : Polygon) : ℤ := (P.left (P.slopes.max' P.slopes_ne)).1
def xmax (P : Polygon) : ℤ := (P.right (P.slopes.min' P.slopes_ne)).1

theorem xmin_le (P : Polygon) {p : ℤ × ℤ} (hp : p ∈ P.pts) : P.xmin ≤ p.1 :=
  P.least_x (Finset.Subset.refl _) P.slopes_ne hp

theorem le_xmax (P : Polygon) {p : ℤ × ℤ} (hp : p ∈ P.pts) : p.1 ≤ P.xmax :=
  P.greatest_x (Finset.Subset.refl _) P.slopes_ne hp

theorem left_eq (P : Polygon) (hP : P.slopes ⊆ S) (hn : S.Nonempty) :
    (P.left (S.max' hn)).1 = P.xmin :=
  le_antisymm (P.least_x hP hn (P.left_mem _)) (P.xmin_le (P.left_mem _))

theorem right_eq (P : Polygon) (hP : P.slopes ⊆ S) (hn : S.Nonempty) :
    (P.right (S.min' hn)).1 = P.xmax :=
  le_antisymm (P.le_xmax (P.right_mem _)) (P.greatest_x hP hn (P.right_mem _))

end Polygon
end AlgebraicLifting.Intersection.Edge
