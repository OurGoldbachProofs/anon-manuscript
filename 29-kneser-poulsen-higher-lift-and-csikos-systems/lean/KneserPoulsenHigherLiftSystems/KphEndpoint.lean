import KneserPoulsenHigherLiftSystems.KphGate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

abbrev R3 := EuclideanSpace ℝ (Fin 3)

def vec (x : V) : R3 := WithLp.toLp 2 ![x.1,x.2.1,x.2.2]

theorem vec_sq (a b : V) : dist (vec a) (vec b) ^ 2 = sq (a-b) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [vec,sq,Real.norm_eq_abs,sq_abs,add_assoc]

theorem close (i j : Fin 9) : dist (vec (Q i)) (vec (Q j)) ≤ 4 := by
  by_cases h : i = j
  · simp [h]
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 4)).mp
  rw [vec_sq]
  exact (all_edges i j h).2.1.trans (by norm_num)

def rad (e s : ℝ) (i : Fin 9) := Real.sqrt (weights e i+s)

theorem radius_bounds {e s : ℝ} (he : Side e) (hs : |s| ≤ 1) :
    106 < rad e s 8 ∧ rad e s 8 < 108 ∧ rad e s 0 < 17 ∧
    (∀ i, 15 < rad e s i) ∧ (∀ i, i ≠ 8 → rad e s i < 40) := by
  rw [abs_le] at hs
  have hh (i : Fin 9) : 0 ≤ weights e i+s := by
    rcases he with rfl | rfl <;> fin_cases i <;> norm_num [weights] <;> linarith
  unfold rad
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr ?_,(Real.sqrt_lt (hh _) (by norm_num)).mpr ?_,
    (Real.sqrt_lt (hh _) (by norm_num)).mpr ?_,
    fun i => (Real.lt_sqrt (by norm_num)).mpr ?_,
    fun i hi => (Real.sqrt_lt (hh _) (by norm_num)).mpr ?_⟩
  · norm_num [weights]; linarith
  · norm_num [weights]; linarith
  · norm_num [weights]; linarith
  · rcases he with rfl | rfl <;> fin_cases i <;> norm_num [weights] <;> linarith
  · rcases he with rfl | rfl <;> fin_cases i <;> norm_num at hi <;> norm_num [weights] <;> linarith

def discs (p : Fin 9 → V) (e s : ℝ) (i : Fin 9) :=
  Metric.closedBall (vec (p i)) (rad e s i)

/-- Despite the negative wall tests the endpoint volume changes are both strict. -/
theorem strict_totals {e s : ℝ} (he : Side e) (hs : |s| ≤ 1) :
    MeasureTheory.volume (⋃ i, discs Q e s i) < MeasureTheory.volume (⋃ i, discs P e s i) ∧
    MeasureTheory.volume (⋂ i, discs P e s i) < MeasureTheory.volume (⋂ i, discs Q e s i) := by
  obtain ⟨hl,hu,ha,hr,hb⟩ := radius_bounds he hs
  have hf : 125 < dist (vec (P 8)) (vec (P 0)) := by
    apply (sq_lt_sq₀ (by norm_num) dist_nonneg).mp
    rw [vec_sq]
    norm_num [sq,P]
  have hd : Disjoint (discs P e s 8) (discs P e s 0) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rw [discs,Metric.mem_closedBall,dist_comm] at hx
    rw [discs,Metric.mem_closedBall] at hy
    linarith only [hx,hy,ha,hu,hf,dist_triangle (vec (P 8)) x (vec (P 0))]
  constructor
  · have hq : (⋃ i, discs Q e s i) ⊆ discs Q e s 8 := by
      apply Set.iUnion_subset
      intro i
      by_cases hi : i = 8
      · exact hi ▸ Set.Subset.rfl
      exact Metric.closedBall_subset_closedBall' (by linarith only [hb i hi,close i 8,hl])
    have hh : MeasureTheory.volume (discs Q e s 8) = MeasureTheory.volume (discs P e s 8) := by
      unfold discs
      rw [MeasureTheory.Measure.addHaar_closedBall_center,
        MeasureTheory.Measure.addHaar_closedBall_center _ (vec (P 8))]
    apply lt_of_le_of_lt (MeasureTheory.measure_mono hq)
    rw [hh]
    apply lt_of_lt_of_le _ (MeasureTheory.measure_mono (show discs P e s 8 ∪ discs P e s 0 ⊆
      ⋃ i, discs P e s i from Set.union_subset (Set.subset_iUnion _ 8) (Set.subset_iUnion _ 0)))
    rw [MeasureTheory.measure_union hd Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.lt_add_right MeasureTheory.measure_closedBall_lt_top.ne
      (Metric.measure_closedBall_pos _ _ (by linarith only [hr 0])).ne'
  · have hp : (⋂ i, discs P e s i) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact Set.disjoint_left.mp hd (Set.mem_iInter.mp hx 8) (Set.mem_iInter.mp hx 0)
    have hq : Metric.closedBall (vec (Q 2)) 11 ⊆ ⋂ i, discs Q e s i :=
      Set.subset_iInter fun i => Metric.closedBall_subset_closedBall' (by
        linarith only [close 2 i,hr i])
    rw [hp,MeasureTheory.measure_empty]
    exact lt_of_lt_of_le (Metric.measure_closedBall_pos _ _ (by norm_num))
      (MeasureTheory.measure_mono hq)

end Nine

end KneserPoulsenHigherLiftSystems
