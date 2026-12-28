import KneserPoulsenHigherLiftSystems.KphRadial
import KneserPoulsenHigherLiftSystems.KphAssembly
import KneserPoulsenHigherLiftSystems.KphFibre

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {meet : Bool} {p q : ι → Space d} {w : ι → ℝ}

omit [Fintype ι] [NeZero d] in
theorem cutoff {b s : ℝ} (hw : ∀ i, w i+b ≤ 0) (hs : s < b) :
    baseMass meet p w s = 0 := by
  have he : locus meet p w s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi⟩ := event_exists hx
    linarith only [hi,hs,hw i,sq_nonneg ‖x-p i‖]
  change MeasureTheory.volume.real (locus meet p w s) = 0
  rw [he,MeasureTheory.measureReal_empty]

theorem even_slice (m : ℕ) {b s : ℝ} (hw : ∀ i, w i+b ≤ 0) (hs : b < s) :
    liftedMass (2*(m+1)) meet p w s =
      (Real.pi^(m+1) / m.factorial) * moment m b (baseMass meet p w) s := by
  let : NeZero (2*(m+1)) := ⟨by omega⟩
  have unit : MeasureTheory.volume.real
      (Metric.ball (0 : Space (2*(m+1))) 1) =
      Real.pi^(m+1) / ((m+1).factorial:ℝ) := by
    rw [MeasureTheory.measureReal_def,
      InnerProductSpace.volume_ball_of_dim_even (k := m+1)
        finrank_euclideanSpace_fin]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi^(m+1) / ((m+1).factorial:ℝ) by positivity)]
  rw [fibre]
  have h := MeasureTheory.integral_fun_norm_addHaar
    (MeasureTheory.volume : MeasureTheory.Measure (Space (2*(m+1))))
    (fun y => baseMass meet p w (s-y^2))
  rw [h,unit,finrank_euclideanSpace_fin,show 2*(m+1)-1 = 2*m+1 by omega]
  simp only [nsmul_eq_mul,smul_eq_mul]
  rw [← radial_moment m hs (mass_continuous meet p w)
      (fun _ hu => cutoff hw hu),Nat.factorial_succ]
  push_cast
  field_simp

theorem two_slice {b : ℝ} (hw : ∀ i, w i+b ≤ 0) : TwoSlice meet p w b := by
  refine ⟨mass_continuous _ _ _,fun s hs => ?_⟩
  simpa only [Nat.zero_add,Nat.mul_one,pow_one,Nat.factorial_zero,Nat.cast_one,div_one,
    moment_zero] using even_slice (meet := meet) (p := p) 0 hw hs

/-- Iterate the ordinary derivative locally above the lower cutoff. -/
theorem invert_moment {F G : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (m : ℕ)
    (hG : ∀ s, b < s → G s = a * moment m b F s) {s : ℝ} (hs : b < s) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[m+1]) G s = a * m.factorial * F s := by
  induction m generalizing G a with
  | zero =>
    have hd := ((moment_base b s hF).const_mul a).congr_of_eventuallyEq
      (f₁ := G) ((lt_mem_nhds hs).mono fun t ht => hG t ht)
    simpa using hd.deriv
  | succ m ih =>
    have he (u : ℝ) (hu : b < u) : deriv G u = a * ((m:ℝ)+1) * moment m b F u := by
      have hd := ((moment_deriv m b u hF).const_mul a).congr_of_eventuallyEq
        (f₁ := G) ((lt_mem_nhds hu).mono fun t ht => hG t ht)
      rw [hd.deriv,mul_assoc]
    rw [Function.iterate_succ_apply,ih he,Nat.factorial_succ]
    push_cast
    ring

theorem even_recovery (m : ℕ) {s b : ℝ} (hw : ∀ i, w i+b ≤ 0) (hs : b < s) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[m+1]) (liftedMass (2*(m+1)) meet p w) s =
      Real.pi^(m+1) * baseMass meet p w s := by
  rw [invert_moment (mass_continuous meet p w) m (fun _ h => even_slice m hw h) hs]
  field_simp

theorem close_rank (o : ι) (hr : joint o p q ≤ d+2 ∨ defect o p q ≤ 5)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (hv : FirstVariation 2 meet p q w) : 0 ≤ baseGain meet p q w 0 := by
  obtain ⟨j,-,hj⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  let b := -|w j|-1
  have hb : b < 0 := by unfold b; linarith only [abs_nonneg (w j)]
  have hw (i : ι) : w i + b ≤ 0 := by
    unfold b
    linarith only [le_abs_self (w j),hj i (Finset.mem_univ _)]
  exact rank_descent o hr hc hb (two_slice hw) (two_slice hw) hv

/-- Only the integrated variation identities remain external. -/
theorem rank_inequalities (o : ι) (hr : joint o p q ≤ d+2 ∨ defect o p q ≤ 5)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (r : ι → ℝ) (hpos : ∀ i, 0 ≤ r i)
    (hv : ∀ m : Bool, FirstVariation 2 m p q (fun i => r i^2)) :
    MeasureTheory.volume.real (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume.real (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume.real (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume.real (⋂ i, Metric.closedBall (q i) (r i)) := by
  have h₁ := close_rank o hr hc (hv false)
  have h₂ := close_rank o hr hc (hv true)
  have he (z : ι → Space d) (i : ι) :
      {x | ‖x-z i‖^2 ≤ r i^2} = Metric.closedBall (z i) (r i) := by
    ext x
    rw [Set.mem_ofPred_eq,Metric.mem_closedBall,dist_eq_norm,sq_le_sq₀ (norm_nonneg _) (hpos i)]
  simp only [baseGain,oriented,baseMass,event,Bool.false_eq_true,↓reduceIte,add_zero,
    Set.ofPred_exists,Set.ofPred_forall,he,sub_nonneg] at h₁ h₂
  exact ⟨h₁,h₂⟩

end KneserPoulsenHigherLiftSystems
