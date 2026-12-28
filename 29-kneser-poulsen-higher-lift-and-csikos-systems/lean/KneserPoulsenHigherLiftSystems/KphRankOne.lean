import KneserPoulsenHigherLiftSystems.KphSpectral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type*} [Fintype ι]

theorem one_psd {A : Matrix ι ι ℝ} (hr : A.rank ≤ 1)
    (hs : A.IsHermitian) (hd : ∀ i, 0 ≤ A i i) : A.PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro x
  rw [star_trivial]
  by_cases hz : A.mulVec x = 0
  · rw [hz,dotProduct_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change A.mulVec x i ≠ 0 at hi
  let R := LinearMap.range A.mulVecLin
  let y : R := A.mulVecLin.rangeRestrict x
  have hy : y ≠ 0 := fun h => hz (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank ℝ R := Module.finrank_pos_iff.mpr ⟨y,0,hy⟩
  have he : Module.finrank ℝ R = 1 := le_antisymm hr hpos
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one he hy
    (A.mulVecLin.rangeRestrict (Pi.single i 1))
  have hc' : c • A.mulVec x = A.col i := by
    rw [← Matrix.mulVec_single_one]
    exact congrArg Subtype.val hc
  have hi' : c * A.mulVec x i = A i i := congrFun hc' i
  have hcq : c * dotProduct x (A.mulVec x) = A.mulVec x i := by
    rw [← smul_eq_mul,← dotProduct_smul,hc',dotProduct_comm]
    change dotProduct (A.col i) x = dotProduct (A i) x
    have hcol : A.col i = A i := by
      funext j
      change A j i = A i j
      simpa only [star_trivial] using hs.apply i j
    rw [hcol]
  have hn : c ≠ 0 := fun h => hi (by rw [← hcq,h,zero_mul])
  exact nonneg_of_mul_nonneg_right
    (show 0 ≤ c^2 * dotProduct x (A.mulVec x) by
      rw [sq,mul_assoc,hcq,hi']
      exact hd i) (sq_pos_of_ne_zero hn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem defect_one_psd (o : ι) {p q : ι → E}
    (hr : defect o p q ≤ 1)
    (h : ∀ i, dist (q i) (q o) ≤ dist (p i) (p o)) :
    (polar o (edm p) - polar o (edm q)).PosSemidef := by
  apply one_psd hr
  · rw [polar_edm,polar_edm]
    exact (Matrix.posSemidef_gram _ _).isHermitian.sub (Matrix.posSemidef_gram _ _).isHermitian
  intro i
  rw [Matrix.sub_apply,polar_edm,polar_edm,Matrix.gram_apply,Matrix.gram_apply,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,sub_nonneg,sq_le_sq₀
      (norm_nonneg _) (norm_nonneg _)]
  simpa only [anchor,dist_eq_norm] using h i

theorem rank_one_volume [Nonempty ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (o : ι) {p q : ι → E} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hd : defect o p q ≤ 1) (h : ∀ i, dist (q i) (q o) ≤ dist (p i) (p o)) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume (⋂ i, Metric.closedBall (q i) (r i)) :=
  Transport.psd_volume o hr (defect_one_psd o hd h)

/-- One short collinear contraction cannot have a common unit-sphere witness. -/
theorem unit_obstruction (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ‖x-y‖ ≤ 1/2) (hzy : ‖z-y‖ ≤ 1/2) : ‖x-z‖ < 49/50 := by
  have a := sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr hxy
  have b := sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr hzy
  rw [norm_sub_sq_real,hx,hy] at a
  rw [norm_sub_sq_real,hz,hy] at b
  have c := (le_abs_self _).trans (abs_real_inner_le_norm (x+z) y)
  rw [inner_add_left,hy] at c
  have d : 7/4 ≤ ‖x+z‖ := by linarith
  have e := parallelogram_law_with_norm ℝ x z
  rw [hx,hz] at e
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) < 49/50).le).mp
  linarith only [e,pow_le_pow_left₀ (by norm_num) d 2]

end KneserPoulsenHigherLiftSystems
