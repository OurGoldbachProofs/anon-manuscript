import KneserPoulsenHigherLiftSystems.KphSoftLimit
import KneserPoulsenHigherLiftSystems.KphMinimal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem mass_shift (a : ℝ) (w : ι → ℝ) (p : ι → E) (o : ι) :
    mass a w (anchor o p) = mass a w p := by
  have he : shell a w (anchor o p) = fun x => shell a w p (x+p o) := by
    funext x
    have ht : total a w (anchor o p) x = total a w p (x+p o) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weight,weight,anchor,show x-(p i-p o) = x+p o-p i by abel]
    rw [shell,shell,den,den,ht]
  rw [mass,mass,he,MeasureTheory.integral_add_right_eq_self]

theorem congruent (a : ℝ) (w : ι → ℝ) (o : ι) {p q : ι → E} (he : edm p = edm q) :
    mass a w p = mass a w q := by
  have h := congrArg (polar o) he
  rw [polar_edm,polar_edm] at h
  obtain ⟨L,hL⟩ := align_gram h
  have hs (x : E) : shell a w (anchor o p) (L x) = shell a w (anchor o q) x := by
    have ht : total a w (anchor o p) (L x) = total a w (anchor o q) x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weight,weight,← hL,← map_sub,L.norm_map]
    rw [shell,shell,den,den,ht]
  rw [← mass_shift a w p o,← mass_shift a w q o,mass,mass,← L.measurePreserving.integral_comp
    L.toHomeomorph.measurableEmbedding]
  simp_rw [hs]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fit {m : ℕ} (hm : m ≤ Module.finrank ℝ E) :
    Nonempty (Space m →ₗᵢ[ℝ] E) := by
  obtain ⟨s,hs,hi⟩ := exists_finset_linearIndependent_of_le_finrank hm
  let U := Submodule.span ℝ (Set.range (Subtype.val : s → E))
  have hu : Module.finrank ℝ U = m := (finrank_span_eq_card hi).trans
    ((Fintype.card_coe s).trans hs)
  let L := (stdOrthonormalBasis ℝ (Space m)).equiv (stdOrthonormalBasis ℝ U)
    (finCongr (finrank_euclideanSpace_fin.trans hu.symm))
  exact ⟨U.subtypeₗᵢ.comp L.toLinearIsometry⟩

variable {d : ℕ}

omit [Fintype ι] in
theorem edm_embed (p : ι → Space d) : edm (embed ∘ p) = edm p := by
  funext i j
  rw [edm,WithLp.prod_norm_sq_eq_of_L2]
  simp [embed,edm]

/-- Endpoints can be given up to arbitrary rigid motions in the larger space. -/
theorem path [NeZero d] (o : ι) (p q : ι → Space d) (w : ι → ℝ) (meet : Bool)
    {z : ℝ → ι → Plus d} {u v : ℝ} (hu : u ≤ v)
    (hp : edm (z u) = edm p) (hq : edm (z v) = edm q)
    (hz : ∀ i, ContDiff ℝ 1 (fun r => z r i))
    (hc : ∀ i j, AntitoneOn (fun r => dist (z r i) (z r j)) (Set.Icc u v)) :
    orient meet * baseMass meet p w 0 ≤ orient meet * baseMass meet q w 0 := by
  let : Nonempty ι := ⟨o⟩
  refine le_of_tendsto_of_tendsto' (limit p w meet) (limit q w meet) ?_
  intro n
  have ha := temp_ne meet n
  have h := ordered w ha hz hu hc
  rw [congruent _ _ o (hp.trans (edm_embed p).symm),
    congruent _ _ o (hq.trans (edm_embed q).symm),slice ha,slice ha] at h
  exact le_of_mul_le_mul_left h Real.pi_pos

theorem via_joint [NeZero d] (o : ι) {p q : ι → Space d}
    (hr : joint o p q ≤ d+2)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (w : ι → ℝ) (meet : Bool) :
    orient meet * baseMass meet p w 0 ≤ orient meet * baseMass meet q w 0 := by
  obtain ⟨z,hz,hm,ha⟩ := Minimal.smooth_minimal o p q
  have hd : Module.finrank ℝ (Plus d) = d+2 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space 2)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨L⟩ := fit (hr.trans_eq hd.symm)
  let g (t : ℝ) := L ∘ z t
  have he (t) : edm (g t) = mixTable p q (Real.sin t^2) := by
    rw [← hm]
    funext i j
    rw [edm,edm]
    simp only [g,Function.comp_apply,← map_sub,L.norm_map]
  apply path o p q w meet (z := g) (u := 0) (v := Real.pi/2) (by positivity)
  · rw [he]
    funext i j
    simp [mixTable]
  · rw [he]
    funext i j
    simp [mixTable]
  · exact fun i => L.contDiff.comp (hz i 1)
  intro i j
  simp only [g,Function.comp_apply,L.dist_map]
  exact ha i j (hc i j)

end Soft

/-- All finite families satisfying the joint-rank bound, with no variation hypothesis. -/
theorem rank_volume {ι : Type} [Fintype ι] {d : ℕ} [NeZero d]
    (o : ι) {p q : ι → Space d} (hr : joint o p q ≤ d+2 ∨ defect o p q ≤ 5)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (r : ι → ℝ) (hpos : ∀ i, 0 ≤ r i) :
    MeasureTheory.volume.real (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume.real (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume.real (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume.real (⋂ i, Metric.closedBall (q i) (r i)) := by
  have hj : joint o p q ≤ d+2 := by
    have hm := dimension_bound o p q
    rw [finrank_euclideanSpace_fin] at hm
    omega
  have h₁ := Soft.via_joint o hj hc (fun i => r i^2) false
  have h₂ := Soft.via_joint o hj hc (fun i => r i^2) true
  have he (z : ι → Space d) (i : ι) :
      {x | ‖x-z i‖^2 ≤ r i^2} = Metric.closedBall (z i) (r i) := by
    ext x
    rw [Set.mem_ofPred_eq,Metric.mem_closedBall,dist_eq_norm,sq_le_sq₀ (norm_nonneg _) (hpos i)]
  simp only [Soft.orient,baseMass,event,Bool.false_eq_true,↓reduceIte,add_zero,
    Set.ofPred_exists,Set.ofPred_forall,he,one_mul,neg_mul,neg_le_neg_iff] at h₁ h₂
  exact ⟨h₁,h₂⟩

end KneserPoulsenHigherLiftSystems
