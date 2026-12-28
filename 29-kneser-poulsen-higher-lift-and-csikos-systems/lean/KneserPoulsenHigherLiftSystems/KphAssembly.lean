import KneserPoulsenHigherLiftSystems.KphInterfaces
import KneserPoulsenHigherLiftSystems.KphDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {d : ℕ} {ι : Type} [Fintype ι] {p q : ι → Space d} {w : ι → ℝ} {meet : Bool}

theorem fits_of_joint (o : ι) {n : ℕ} (h : joint o p q ≤ n) : Fits n p q := by
  intro t ht hu
  obtain ⟨m,hm,z,hz⟩ := (exact_dimension o p q ht hu n).mp h
  exact ⟨m,hm,z,fun i j => congrFun (congrFun hz i) j⟩

theorem fits_of_defect (o : ι) {k : ℕ} (h : defect o p q ≤ 2*k+1) : Fits (d+k) p q := by
  apply fits_of_joint o
  have hb := dimension_bound o p q
  rw [finrank_euclideanSpace_fin] at hb
  omega

omit [Fintype ι] in
theorem two_slice_derivative {b : ℝ} (hb : b < 0) (h : TwoSlice meet p w b) :
    HasDerivAt (liftedMass 2 meet p w) (Real.pi * baseMass meet p w 0) 0 := by
  have hf := intervalIntegral.integral_hasDerivAt_right (h.1.intervalIntegrable b 0)
    (h.1.stronglyMeasurableAtFilter _ _) h.1.continuousAt
  exact (hf.const_mul Real.pi).congr_of_eventuallyEq
    ((lt_mem_nhds hb).mono fun s hs => h.2 s hs)

omit [Fintype ι] in
theorem oriented_derivative {b : ℝ} (hb : b < 0) (hp : TwoSlice meet p w b)
    (hq : TwoSlice meet q w b) :
    HasDerivAt (liftGain 2 meet p q w) (Real.pi * baseGain meet p q w 0) 0 := by
  have a := two_slice_derivative hb hp
  have c := two_slice_derivative hb hq
  cases meet
  · simp only [baseGain,oriented,Bool.false_eq_true,↓reduceIte,mul_sub]
    exact a.sub c
  · simp only [baseGain,oriented,↓reduceIte,mul_sub]
    exact c.sub a

theorem monotone_gain {k : ℕ} (f : Fits (d+k) p q)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (h : FirstVariation k meet p q w) : Monotone (liftGain k meet p q w) := by
  obtain ⟨ν,hn,eq⟩ := h f
  intro a b hab
  rw [eq,eq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hw := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hc i j)
  rw [dist_eq_norm,dist_eq_norm] at hw
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (MeasureTheory.measureReal_mono (Set.Iic_subset_Iic.mpr hab) (hn i j b))
      (sub_nonneg.mpr hw)) (by norm_num)

/-- Conditional dimensional descent. The volume comparisons are derived from
the two input identities, the signs of the edge weights and the rank estimate. -/
theorem rank_descent (o : ι) (hr : joint o p q ≤ d+2 ∨ defect o p q ≤ 5)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    {b : ℝ} (hb : b < 0) (hp : TwoSlice meet p w b) (hq : TwoSlice meet q w b)
    (hv : FirstVariation 2 meet p q w) :
    0 ≤ baseGain meet p q w 0 := by
  have f : Fits (d+2) p q :=
    hr.elim (fun h => fits_of_joint o h) (fun h => fits_of_defect o h)
  have h := (monotone_gain f hc hv).deriv_nonneg (x := 0)
  rw [(oriented_derivative hb hp hq).deriv] at h
  exact nonneg_of_mul_nonneg_right h Real.pi_pos

end KneserPoulsenHigherLiftSystems
