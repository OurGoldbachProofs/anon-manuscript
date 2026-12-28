import KneserPoulsenHigherLiftSystems.KphShell
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Ratio

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : MeasureTheory.Measure E)

def cap (a b : E) (R : ℝ) : ℝ :=
  μ.real (Metric.closedBall a R \ Metric.closedBall b R)

variable [MeasureTheory.Measure.IsAddHaarMeasure μ]

theorem cap_translate (a b v : E) (R : ℝ) : cap μ (a+v) (b+v) R = cap μ a b R := by
  unfold cap MeasureTheory.Measure.real
  rw [← MeasureTheory.measure_preimage_add_right μ v]
  congr 2
  ext x
  simp only [Set.mem_preimage,Set.mem_sdiff,Metric.mem_closedBall,dist_add_right]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [BorelSpace E] in
theorem cap_triangle (a b c : E) (R : ℝ) :
    cap μ a c R ≤ cap μ a b R + cap μ b c R := by
  have hfin (p q : E) : μ (Metric.closedBall p R \ Metric.closedBall q R) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) MeasureTheory.measure_closedBall_lt_top
  refine le_trans (MeasureTheory.measureReal_mono ?_
    (MeasureTheory.measure_union_lt_top (hfin a b) (hfin b c)).ne)
    (MeasureTheory.measureReal_union_le _ _)
  intro x hx
  by_cases h : x ∈ Metric.closedBall b R
  · exact Or.inr ⟨h,hx.2⟩
  · exact Or.inl ⟨hx.1,h⟩

theorem cap_chain (a b : E) (R : ℝ) (m : ℕ) :
    cap μ a (a + (m:ℝ) • (b-a)) R ≤ (m:ℝ) * cap μ a b R := by
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    have eq : a + ((m:ℝ) • (b-a) + (b-a)) = b + (m:ℝ) • (b-a) := by abel
    rw [eq]
    refine (cap_triangle μ a (a+(m:ℝ) • (b-a)) _ R).trans (add_le_add ih ?_)
    exact (cap_translate μ a b _ R).le

theorem cap_lower {a b : E} {R : ℝ} (hr : 0 < R) (hu : dist a b ≤ 3*R) :
    dist a b * vol μ R ≤ 5*R * cap μ a b R := by
  have hn : 0 ≤ cap μ a b R := MeasureTheory.measureReal_nonneg
  rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact mul_nonneg (by positivity) hn
  let m := ⌊2*R / dist a b⌋₊ + 1
  have hm : 2*R < (m:ℝ) * dist a b := by
    apply (div_lt_iff₀ h).mp
    simpa only [m,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*R/dist a b)
  have hm' : (m:ℝ)*dist a b ≤ 5*R := by
    have f := (le_div_iff₀ h).mp (Nat.floor_le (by positivity : 0 ≤ 2*R/dist a b))
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have hd : R + R < dist a (a + (m:ℝ) • (b-a)) := by
    rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
      ← dist_eq_norm,dist_comm b a]
    linarith
  have chain := cap_chain μ a b R m
  unfold cap at chain
  rw [sdiff_eq_self_iff_disjoint.mpr (Metric.closedBall_disjoint_closedBall hd).symm,at_center] at chain
  have h1 := mul_le_mul_of_nonneg_left chain h.le
  have h2 := mul_le_mul_of_nonneg_right hm' hn
  unfold cap at hn h2 ⊢
  linarith only [h1,h2]

theorem cap_eq (a b : E) (R : ℝ) :
    cap μ a b R + μ.real (Metric.closedBall a R ∩ Metric.closedBall b R) = vol μ R := by
  rw [← at_center μ a R]
  exact MeasureTheory.measureReal_sdiff_add_inter Metric.isClosed_closedBall.measurableSet
    MeasureTheory.measure_closedBall_lt_top.ne

theorem pair {a b : E} {R S l : ℝ} (hl : Small (Module.finrank ℝ E) l)
    (hr : 0 < R) (hu : dist a b ≤ 3*R) (hs : |S-R| ≤ l * dist a b) :
    vol μ (R+2*l*dist a b) ≤ μ.real (Metric.closedBall a R ∪ Metric.closedBall b S) ∧
    μ.real (Metric.closedBall a R ∩ Metric.closedBall b S) ≤ vol μ (R-2*l*dist a b) := by
  let D := dist a b
  have nn := mul_nonneg hl.1 (dist_nonneg (x := a) (y := b))
  have hΔ : vol μ (R+2*l*D) - vol μ (R-2*l*D) ≤ cap μ a b R := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 5*R)
    exact (volume_bands μ hl hr dist_nonneg (by linarith : dist a b ≤ 20*R)).1.trans
      (cap_lower μ hr hu)
  have m : R-2*l*D ≤ S ∧ S ≤ R+2*l*D := by
    unfold D
    constructor <;> linarith only [abs_le.mp hs,nn]
  have v (r s : ℝ) (h : r ≤ s) : vol μ r ≤ vol μ s :=
    MeasureTheory.measureReal_mono (Metric.closedBall_subset_closedBall h)
      MeasureTheory.measure_closedBall_lt_top.ne
  have balance (r : ℝ) :
      μ.real (Metric.closedBall a R ∪ Metric.closedBall b r) +
        μ.real (Metric.closedBall a R ∩ Metric.closedBall b r) = vol μ R + vol μ r := by
    rw [← at_center μ a R,← at_center μ b r]
    exact MeasureTheory.measureReal_union_add_inter Metric.isClosed_closedBall.measurableSet
      MeasureTheory.measure_closedBall_lt_top.ne MeasureTheory.measure_closedBall_lt_top.ne
  have eq := cap_eq μ a b R
  change vol μ (R+2*l*D) ≤ _ ∧ _ ≤ vol μ (R-2*l*D)
  have vm := v _ _ (show R-2*l*D ≤ R by unfold D; linarith)
  have vp := v _ _ (show R ≤ R+2*l*D by unfold D; linarith)
  rcases le_total S R with h | h
  · have small := MeasureTheory.measureReal_mono (μ := μ)
      (Set.inter_subset_inter_right (Metric.closedBall a R)
        (Metric.closedBall_subset_closedBall (x := b) h))
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left)
        MeasureTheory.measure_closedBall_lt_top).ne
    constructor <;> linarith only [eq,small,balance S,hΔ,v _ _ m.1,vp]
  · have big := MeasureTheory.measureReal_mono (μ := μ)
      (Set.union_subset_union_right (Metric.closedBall a R)
        (Metric.closedBall_subset_closedBall (x := b) h))
      (MeasureTheory.measure_union_lt_top MeasureTheory.measure_closedBall_lt_top
        MeasureTheory.measure_closedBall_lt_top).ne
    constructor <;> linarith only [eq,big,balance S,balance R,hΔ,v _ _ m.2,vm]

end Ratio

end KneserPoulsenHigherLiftSystems
