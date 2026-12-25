import AlgebraicLifting.Intersection.EdgeGcd

/-! # Additivity of directed boundary length

Summing the half-open counts across all slopes counts every integral
vertex once, even when the input set contains redundant generators. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

theorem roof_xmin_add (P Q : Polygon) :
    (P+Q).roof (P+Q).xmin = P.roof P.xmin + Q.roof Q.xmin := by
  let S := P.slopes ∪ Q.slopes ∪ (P+Q).slopes
  have hp : P.slopes ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : Q.slopes ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hr : (P+Q).slopes ⊆ S := Finset.subset_union_right
  have hn := P.slopes_ne.mono hp
  rw [← (P+Q).left_eq hr hn, ← P.left_eq hp hn, ← Q.left_eq hq hn,
    left_height, left_height, left_height, left_add, Prod.snd_add, Int.cast_add]

theorem roof_xmax_add (P Q : Polygon) :
    (P+Q).roof (P+Q).xmax = P.roof P.xmax + Q.roof Q.xmax := by
  let S := P.slopes ∪ Q.slopes ∪ (P+Q).slopes
  have hp : P.slopes ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : Q.slopes ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hr : (P+Q).slopes ⊆ S := Finset.subset_union_right
  have hn := P.slopes_ne.mono hp
  rw [← (P+Q).right_eq hr hn, ← P.right_eq hp hn, ← Q.right_eq hq hn,
    right_height, right_height, right_height, right_add, Prod.snd_add, Int.cast_add]

theorem roof_delta (P : Polygon) {s : ℝ} {k : ℤ}
    (hk : k ∈ Finset.Ioc (P.left s).1 (P.right s).1) :
    P.roof k = s*((k-(P.left s).1 : ℤ) : ℝ) + (P.left s).2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hk
  rw [P.roof_on s ⟨Int.cast_le.mpr ha.le, Int.cast_le.mpr hb⟩, support, score, Int.cast_sub]
  ring

open scoped Classical in
def upperLength (P : Polygon) : ℝ :=
  ∑ k ∈ Finset.Ioc P.xmin P.xmax, if ∃ z : ℤ, P.roof k = z then (1 : ℝ) else 0

open scoped Classical in
theorem length_count (P : Polygon) (s : ℝ) :
    (∑ k ∈ Finset.Ioc (P.left s).1 (P.right s).1,
      if ∃ z : ℤ, P.roof k = z then (1 : ℝ) else 0) = P.length s := by
  rw [Finset.sum_boole, Nat.cast_inj]
  rcases (P.dx_nonneg s).eq_or_lt with h|h
  · obtain ⟨_,hl⟩ := P.length_zero h.symm
    have he := sub_eq_zero.mp (show (P.right s).1 - (P.left s).1 = 0 from h.symm)
    simp [hl, he]
  have hu := P.stepX_pos h
  have hm (j : ℤ) :
      (P.left s).1 + P.stepX s * j ∈ Finset.Ioc (P.left s).1 (P.right s).1 ↔
        j ∈ Finset.Ioc (0 : ℤ) (P.length s) := by
    rw [Finset.mem_Ioc, Finset.mem_Ioc, lt_add_iff_pos_right,
      add_comm, ← le_sub_iff_add_le, ← dx, ← P.scale_stepX s, mul_le_mul_iff_right₀ hu]
    exact and_congr_left' (by simpa using (mul_lt_mul_iff_right₀ hu (b := 0) (c := j)))
  have hc : (Finset.Ioc (0 : ℤ) (P.length s)).card = P.length s := by
    rw [Int.card_Ioc, sub_zero, Int.toNat_natCast]
  refine Eq.trans (Eq.symm ?_) hc
  apply Finset.card_bij (fun j _ => (P.left s).1 + P.stepX s * j)
  · intro j hj
    have hh := (hm j).mpr hj
    refine Finset.mem_filter.mpr ⟨hh, P.stepY s * j + (P.left s).2, ?_⟩
    rw [P.roof_delta hh, add_sub_cancel_left, Int.cast_add, Int.cast_mul, Int.cast_mul,
      P.stepY_eq h, mul_assoc]
  · intro i _ j _ he
    exact mul_left_cancel₀ hu.ne' (add_left_cancel he)
  · intro k hk
    obtain ⟨hk', z, hz⟩ := Finset.mem_filter.mp hk
    have he : s * ((k-(P.left s).1 : ℤ) : ℝ) = ((z-(P.left s).2 : ℤ) : ℝ) := by
      rw [Int.cast_sub z, ← hz, P.roof_delta hk', add_sub_cancel_right]
    obtain ⟨j,hj⟩ := P.step_dvd h he
    have eq : (P.left s).1 + P.stepX s*j = k := by rw [← hj, add_sub_cancel]
    exact ⟨j, (hm j).mp (by rw [eq]; exact hk'), eq⟩

theorem upperLength_eq (P : Polygon) {S : Finset ℝ} (hP : P.slopes ⊆ S) :
    P.upperLength = ∑ s ∈ S, (P.length s : ℝ) := by
  classical
  have hn := P.slopes_ne.mono hP
  let D (a b : ℤ × ℤ) (w : ℝ) :=
    a.1 ≤ b.1 ∧ (∑ k ∈ Finset.Ioc a.1 b.1,
      if ∃ z : ℤ, P.roof k = z then (1 : ℝ) else 0) = w
  have hc : ∀ {p q u x y}, D p q x → D q u y → D p u (x+y) := by
    intro p q u x y hx hy
    refine ⟨hx.1.trans hy.1, ?_⟩
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hx.1 hy.1,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), hx.2, hy.2]
  have H := (stitch P.left P.right D (fun s => P.length s)
    (fun s => ⟨P.ordered s, P.length_count s⟩) hc S hn (fun _ _ => P.meeting hP)).2
  rw [P.left_eq hP hn, P.right_eq hP hn] at H
  exact H

theorem upperLength_add (P Q : Polygon) :
    (P+Q).upperLength = P.upperLength + Q.upperLength := by
  let S := P.slopes ∪ Q.slopes ∪ (P+Q).slopes
  have hp : P.slopes ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : Q.slopes ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hr : (P+Q).slopes ⊆ S := Finset.subset_union_right
  rw [(P+Q).upperLength_eq hr, P.upperLength_eq hp, Q.upperLength_eq hq]
  simp only [length_add, Nat.cast_add, Finset.sum_add_distrib]

end Polygon
end AlgebraicLifting.Intersection.Edge
