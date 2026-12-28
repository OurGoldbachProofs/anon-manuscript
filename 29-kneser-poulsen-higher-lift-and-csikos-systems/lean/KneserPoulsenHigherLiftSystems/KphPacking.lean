import KneserPoulsenHigherLiftSystems.KphLens
import KneserPoulsenHigherLiftSystems.KphSelect
import KneserPoulsenHigherLiftSystems.KphPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Ratio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]

/-- In one Voronoi cell we need just the central ball and part of one satellite. -/
theorem cell_estimate {l R S : ℝ} (hl : Small (Module.finrank ℝ E) l)
    {a b : E} (hr : 0 < R) (hu : dist a b ≤ 20*R) (hs : |S-R| ≤ l*dist a b) :
    ∃ A : Set E, IsCompact A ∧ A ⊆ Metric.closedBall a R ∪ Metric.closedBall b S ∧
      (∀ q, 16*R < dist a q → dist b a ≤ dist b q → ∀ x ∈ A, dist x a < dist x q) ∧
      vol μ (R+2*l*dist a b) ≤ μ.real A := by
  have hgap := hl.scaled dist_nonneg hu
  by_cases h : dist a b ≤ 2*R
  · refine ⟨_, (isCompact_closedBall a R).union (isCompact_closedBall b S), Set.Subset.rfl, ?_,
      (pair μ hl hr (by linarith : dist a b ≤ 3*R) hs).1⟩
    intro q hq _ x hx
    apply interior_ball hq
    rcases hx with hx | hx
    · rw [Metric.mem_closedBall] at hx
      linarith only [hr,hx]
    · rw [Metric.mem_closedBall] at hx
      linarith only [dist_triangle x b a,dist_comm a b,(abs_le.mp hs).2,hgap,h,hx,hr]
  · have hd := inset_dist a b
    have sep : R+R/4 < dist a (inset a b) := by
      linarith only [dist_triangle a (inset a b) b,h,hd,hr]
    have sub : Metric.closedBall (inset a b) (R/4) ⊆ Metric.closedBall b S :=
      Metric.closedBall_subset_closedBall' (by linarith only [hd,hu,hgap,(abs_le.mp hs).1])
    refine ⟨_,(isCompact_closedBall a R).union (isCompact_closedBall (inset a b) (R/4)),
      Set.union_subset_union_right _ sub,?_,?_⟩
    · intro q hq hb x hx
      rcases hx with hx | hx
      · rw [Metric.mem_closedBall] at hx
        exact interior_ball hq (by linarith only [hr,hx])
      · exact inset_nearer hq hb hx
    · rw [MeasureTheory.measureReal_union (Metric.closedBall_disjoint_closedBall sep)
        Metric.isClosed_closedBall.measurableSet MeasureTheory.measure_closedBall_lt_top.ne
          MeasureTheory.measure_closedBall_lt_top.ne, at_center,at_center]
      have mono : vol μ (R-2*l*dist a b) ≤ vol μ R := by
        apply MeasureTheory.measureReal_mono (Metric.closedBall_subset_closedBall ?_)
          MeasureTheory.measure_closedBall_lt_top.ne
        linarith only [mul_nonneg hl.1 (dist_nonneg (x := a) (y := b))]
      linarith only [mono,(volume_bands μ hl hr dist_nonneg hu).2]

variable {ι : Type*} [Fintype ι]

theorem packing {p q : ι → E} {r : ι → ℝ} {l : ℝ}
    (hl : Small (Module.finrank ℝ E) l) (hr : ∀ i, 0 < r i)
    (hc : Controlled p r l) (hq : ∀ i j, dist (q i) (q j) ≤ l * dist (p i) (p j)) :
    μ.real (⋃ i, Metric.closedBall (q i) (r i)) ≤
      μ.real (⋃ i, Metric.closedBall (p i) (r i)) := by
  classical
  obtain ⟨S,hsep,hs⟩ := representatives hl hr hc
  choose b hb hm using fun j : S => outermost p j
  let D (j : S) := dist (p j) (p (b j))
  have hu (j : S) : D j ≤ 20*r j := by
    unfold D
    rw [dist_comm]
    exact near_dist hl hr hc hs (hb j)
  have hw (j : S) : |r (b j)-r j| ≤ l*D j := by
    unfold D
    rw [dist_comm]
    exact hc _ _
  choose A ha hsub hnear hvol using fun j : S => cell_estimate μ hl (hr j) (hu j) (hw j)
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hx hy
    have lt (i m : S) (h : i ≠ m) (hi : x ∈ A i) : dist x (p i) < dist x (p m) :=
      hnear i (p m) (hsep i i.property m m.property (fun he => h (Subtype.ext he)))
        (hb i m) x hi
    exact (lt j k hjk hx).not_ge (lt k j hjk.symm hy).le
  let T (j : S) := Metric.closedBall (q j) (r j+2*l*D j)
  have cover : (⋃ i, Metric.closedBall (q i) (r i)) ⊆ ⋃ j, T j := by
    apply Set.iUnion_subset
    intro i
    obtain ⟨j,hj⟩ := closest hs i
    refine Set.subset_iUnion_of_subset j (Metric.closedBall_subset_closedBall' ?_)
    have hd : dist (p i) (p j) ≤ D j := by
      unfold D
      rw [dist_comm (p j)]
      exact hm j i hj
    linarith only [hq i j,(abs_le.mp (hc i j)).2,mul_le_mul_of_nonneg_left hd hl.1]
  have incl : (⋃ j, A j) ⊆ ⋃ i, Metric.closedBall (p i) (r i) := by
    apply Set.iUnion_subset
    intro j
    have hj := Set.subset_iUnion (fun i => Metric.closedBall (p i) (r i))
    exact (hsub j).trans (Set.union_subset (hj j.val) (hj (b j)))
  have fin (v : ι → E) : μ (⋃ i, Metric.closedBall (v i) (r i)) ≠ ⊤ :=
    (isCompact_iUnion (fun i => isCompact_closedBall (v i) (r i))).measure_lt_top.ne
  calc
    _ ≤ μ.real (⋃ j, T j) := MeasureTheory.measureReal_mono cover
      (isCompact_iUnion (fun j => show IsCompact (T j) from isCompact_closedBall _ _)).measure_lt_top.ne
    _ ≤ ∑ j, μ.real (T j) := MeasureTheory.measureReal_iUnion_fintype_le T
    _ ≤ ∑ j, μ.real (A j) := Finset.sum_le_sum fun j _ => (at_center μ _ _).trans_le (hvol j)
    _ = μ.real (⋃ j, A j) := (MeasureTheory.measureReal_iUnion_fintype disj
      (fun j => (ha j).measurableSet) (fun j => (ha j).measure_lt_top.ne)).symm
    _ ≤ _ := MeasureTheory.measureReal_mono incl (fin p)

theorem union_bound {p q : ι → E} {r : ι → ℝ} {l : ℝ}
    (hl : Small (Module.finrank ℝ E) l) (hr : ∀ i, 0 < r i)
    (hq : ∀ i j, dist (q i) (q j) ≤ l * dist (p i) (p j)) :
    μ.real (⋃ i, Metric.closedBall (q i) (r i)) ≤
      μ.real (⋃ i, Metric.closedBall (p i) (r i)) := by
  classical
  have small := packing μ hl (fun i : {i // Keep q r i} => hr i) (kept_radii hq r)
    (fun i j => hq i j)
  refine le_trans (MeasureTheory.measureReal_mono ?_ ?_)
    (small.trans (MeasureTheory.measureReal_mono ?_ ?_))
  · apply Set.iUnion_subset
    intro i
    obtain ⟨j,hj⟩ := keep_cover q r i
    exact Set.subset_iUnion_of_subset j (Metric.closedBall_subset_closedBall' hj)
  · exact (isCompact_iUnion (fun i => isCompact_closedBall _ _)).measure_lt_top.ne
  · exact Set.iUnion_subset fun i => Set.subset_iUnion (fun i => Metric.closedBall (p i) (r i)) i.val
  · exact (isCompact_iUnion (fun i => isCompact_closedBall _ _)).measure_lt_top.ne

end Ratio

end KneserPoulsenHigherLiftSystems
