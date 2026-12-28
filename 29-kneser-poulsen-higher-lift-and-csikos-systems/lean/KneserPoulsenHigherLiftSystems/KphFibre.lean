import KneserPoulsenHigherLiftSystems.KphInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}

def locus (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) : Set (Space d) :=
  {x | event meet fun i => ‖x-p i‖^2 ≤ w i+s}

def tube (k : ℕ) (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) :
    Set (Space d × Space k) :=
  {z | event meet fun i => ‖z.1-p i‖^2 + ‖z.2‖^2 ≤ w i+s}

omit [Fintype ι] in
theorem event_exists {g : ι → Prop} {meet : Bool} (h : event meet g) : ∃ i, g i := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  cases meet
  · exact h
  · exact ⟨i,h i⟩

omit [Nonempty ι] in
theorem event_closed {X : Type*} [TopologicalSpace X] {g : X → ι → Prop}
    (h : ∀ i, IsClosed {x | g x i}) (meet : Bool) :
    IsClosed {x | event meet (g x)} := by
  cases meet
  · simp only [event,Bool.false_eq_true,↓reduceIte,Set.ofPred_exists]
    exact isClosed_iUnion_of_finite h
  · simp only [event,↓reduceIte,Set.ofPred_forall]
    exact isClosed_iInter h

omit [Fintype ι] [Nonempty ι] in
theorem locus_mono (meet : Bool) (p : ι → Space d) (w : ι → ℝ) :
    Monotone (locus meet p w) := by
  intro s t h x hx
  cases meet
  · obtain ⟨i,hi⟩ := (show ∃ i, ‖x-p i‖^2 ≤ w i+s from hx)
    exact ⟨i,hi.trans (by gcongr)⟩
  · exact fun i => (hx i).trans (by gcongr)

theorem locus_compact (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) :
    IsCompact (locus meet p w s) := by
  refine (isCompact_iUnion (fun i => isCompact_closedBall (p i)
    (Real.sqrt (w i+s)))).of_isClosed_subset ?_ ?_
  · apply event_closed
    exact fun i => isClosed_le (by fun_prop) continuous_const
  · intro x hx
    obtain ⟨i,hi⟩ := event_exists hx
    exact Set.mem_iUnion.mpr ⟨i,by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact Real.le_sqrt_of_sq_le hi⟩

theorem tube_compact (k : ℕ) (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) :
    IsCompact (tube k meet p w s) := by
  refine (isCompact_iUnion (fun i => (isCompact_closedBall (p i) (Real.sqrt (w i+s))).prod
    (isCompact_closedBall (0:Space k) (Real.sqrt (w i+s))))).of_isClosed_subset ?_ ?_
  · apply event_closed
    exact fun i => isClosed_le (by fun_prop) continuous_const
  · intro z hz
    obtain ⟨i,hi⟩ := event_exists hz
    refine Set.mem_iUnion.mpr ⟨i,?_,?_⟩
    · rw [Metric.mem_closedBall,dist_eq_norm]
      exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hi)
    · rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
      exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hi)

theorem compact_indicator {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] {A : Set X} (h : IsCompact A) :
    MeasureTheory.Integrable (A.indicator (1 : X → ℝ)) μ := by
  rw [MeasureTheory.integrable_indicator_iff h.measurableSet]
  exact MeasureTheory.integrableOn_const h.measure_lt_top.ne

theorem fibre (k : ℕ) (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) :
    liftedMass k meet p w s = ∫ y : Space k, baseMass meet p w (s-‖y‖^2) := by
  let A := tube k meet p w s
  have ha : IsCompact A := tube_compact _ _ _ _ _
  change MeasureTheory.volume.real A = _
  rw [← MeasureTheory.integral_indicator_one ha.measurableSet]
  have hi : MeasureTheory.Integrable (A.indicator (1 : Space d × Space k → ℝ))
      (MeasureTheory.volume.prod MeasureTheory.volume) := compact_indicator ha
  refine (MeasureTheory.integral_prod_symm _ hi).trans ?_
  apply congrArg (fun f : Space k → ℝ => ∫ y, f y)
  funext y
  let B := locus meet p w (s-‖y‖^2)
  have hb : IsCompact B := locus_compact _ _ _ _
  change _ = MeasureTheory.volume.real B
  rw [← MeasureTheory.integral_indicator_one hb.measurableSet]
  apply congrArg (fun f : Space d → ℝ => ∫ x, f x)
  funext x
  have he : (x,y) ∈ A ↔ x ∈ B := by
    unfold A B tube locus
    simp only [Set.mem_ofPred_eq,← add_sub_assoc,le_sub_iff_add_le]
  by_cases hx : (x,y) ∈ A
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (he.mp hx)]
    rfl
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt he.mpr hx)]

omit [Nonempty ι] in
theorem away [NeZero d] (p : ι → Space d) (w : ι → ℝ) (s : ℝ) :
    ∀ᵐ x ∂MeasureTheory.volume, ∀ i, ‖x-p i‖^2 ≠ w i+s := by
  apply MeasureTheory.ae_all_iff.mpr
  intro i
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_
    (MeasureTheory.Measure.addHaar_sphere _ (p i) (Real.sqrt (w i+s)))
  intro x hx
  have h : ‖x-p i‖^2 = w i+s := not_not.mp hx
  rw [Metric.mem_sphere,dist_eq_norm,← h,Real.sqrt_sq (norm_nonneg _)]

omit [Nonempty ι] in
theorem locally_constant (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ)
    (x : Space d) (hx : ∀ i, ‖x-p i‖^2 ≠ w i+s) :
    ContinuousAt (fun t => (locus meet p w t).indicator (1 : Space d → ℝ) x) s := by
  have hg : ∀ᶠ t in nhds s, ∀ i, (‖x-p i‖^2 ≤ w i+t ↔ ‖x-p i‖^2 ≤ w i+s) := by
    apply Filter.eventually_all.mpr
    intro i
    have c : ContinuousAt (fun t => w i+t) s := by fun_prop
    rcases (hx i).lt_or_gt with h | h
    · exact (continuousAt_const.eventually_lt c h).mono
        fun _ ht => iff_of_true ht.le h.le
    · exact (c.eventually_lt continuousAt_const h).mono
        fun _ ht => iff_of_false (not_le.mpr ht) (not_le.mpr h)
  refine (continuousAt_congr (g := fun _ => (locus meet p w s).indicator (1 : Space d → ℝ) x)
    ?_).mpr continuousAt_const
  filter_upwards [hg] with t ht
  have he : x ∈ locus meet p w t ↔ x ∈ locus meet p w s := by
    simp only [locus,Set.mem_ofPred_eq,ht]
  by_cases h : x ∈ locus meet p w t
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mp h)]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt he.mpr h)]

theorem mass_continuous [NeZero d] (meet : Bool) (p : ι → Space d) (w : ι → ℝ) :
    Continuous (baseMass meet p w) := by
  let f (t : ℝ) := (locus meet p w t).indicator (1 : Space d → ℝ)
  have hi (t : ℝ) : MeasureTheory.Integrable (f t) MeasureTheory.volume :=
    compact_indicator (locus_compact _ _ _ _)
  have he : baseMass meet p w = fun t => ∫ x, f t x := by
    funext t
    exact (MeasureTheory.integral_indicator_one
      (locus_compact meet p w t).measurableSet).symm
  rw [he,continuous_iff_continuousAt]
  intro s
  refine MeasureTheory.continuousAt_of_dominated (F := f)
    (Filter.Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    ?_ (hi (s+1)) ((away p w s).mono fun x hx => locally_constant meet p w s x hx)
  filter_upwards [gt_mem_nhds (show s < s+1 by linarith)] with t ht
  apply MeasureTheory.ae_of_all
  intro x
  by_cases h : x ∈ locus meet p w t
  · simp [f,h,locus_mono meet p w ht.le h]
  · simp [f,h,Set.indicator]
    split <;> norm_num

end KneserPoulsenHigherLiftSystems
