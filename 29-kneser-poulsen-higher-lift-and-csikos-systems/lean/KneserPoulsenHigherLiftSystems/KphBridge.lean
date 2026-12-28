import KneserPoulsenHigherLiftSystems.KphDirect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- The intermediate configurations need only lie in the augmented space. -/
def link (o : ι) (P Q : ι → Plus d) : Prop :=
  (∀ i j, dist (Q i) (Q j) ≤ dist (P i) (P j)) ∧ joint o P Q ≤ d+2

theorem link_order (o : ι) {P Q : ι → Plus d} (h : link o P Q)
    {a : ℝ} (ha : a ≠ 0) (w : ι → ℝ) : a*mass a w P ≤ a*mass a w Q := by
  obtain ⟨z,hz,hm,hc⟩ := Minimal.smooth_minimal o P Q
  have hd : Module.finrank ℝ (Plus d) = d+2 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space 2)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨L⟩ := fit (h.2.trans_eq hd.symm)
  let g (t : ℝ) := L ∘ z t
  have he (t) : edm (g t) = mixTable P Q (Real.sin t^2) := by
    rw [← hm]
    funext i j
    rw [edm,edm]
    simp only [g,Function.comp_apply,← map_sub,L.norm_map]
  have hp : edm (g 0) = edm P := by
    rw [he]
    funext i j
    simp [mixTable]
  have hq : edm (g (Real.pi/2)) = edm Q := by
    rw [he]
    funext i j
    simp [mixTable]
  rw [← congruent a w o hp,← congruent a w o hq]
  apply ordered w ha (z := g) (fun i => L.contDiff.comp (hz i 1)) (by positivity)
  intro i j
  simp only [g,Function.comp_apply,L.dist_map]
  exact hc i j (h.1 i j)

theorem chain_order (o : ι) {P Q : ι → Plus d} (h : Relation.ReflTransGen (link o) P Q)
    {a : ℝ} (ha : a ≠ 0) (w : ι → ℝ) : a*mass a w P ≤ a*mass a w Q := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (link_order o he ha w)

theorem chain_limit [NeZero d] (o : ι) {p q : ι → Space d}
    (h : Relation.ReflTransGen (link o) (embed ∘ p) (embed ∘ q)) (w : ι → ℝ) (meet : Bool) :
    orient meet * baseMass meet p w 0 ≤ orient meet * baseMass meet q w 0 := by
  let : Nonempty ι := ⟨o⟩
  refine le_of_tendsto_of_tendsto' (limit p w meet) (limit q w meet) ?_
  intro n
  have he := chain_order o h (temp_ne meet n) w
  rw [slice (temp_ne meet n),slice (temp_ne meet n)] at he
  exact le_of_mul_le_mul_left he Real.pi_pos

theorem chain_volume [NeZero d] (o : ι) {p q : ι → Space d}
    (h : Relation.ReflTransGen (link o) (embed ∘ p) (embed ∘ q))
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    MeasureTheory.volume.real (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume.real (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume.real (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume.real (⋂ i, Metric.closedBall (q i) (r i)) := by
  have h₁ := chain_limit o h (fun i => r i^2) false
  have h₂ := chain_limit o h (fun i => r i^2) true
  have he (z : ι → Space d) (i : ι) :
      {x | ‖x-z i‖^2 ≤ r i^2} = Metric.closedBall (z i) (r i) := by
    ext x
    rw [Set.mem_ofPred_eq,Metric.mem_closedBall,dist_eq_norm,sq_le_sq₀ (norm_nonneg _) (hr i)]
  simp only [orient,baseMass,event,Bool.false_eq_true,↓reduceIte,add_zero,
    Set.ofPred_exists,Set.ofPred_forall,he,one_mul,neg_mul,neg_le_neg_iff] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem joint_span_bound_aux (o : ι) (p : ι → Space d) {m : ℕ} (z : ι → Space m) :
    (polar o (edm p) + polar o (edm z)).rank ≤ d+m := by
  let A := polar o (edm p)
  let B := polar o (edm z)
  have hp : A.rank ≤ d := by
    rw [show A = _ from polar_edm o p]
    exact (gram_bound _).trans_eq finrank_euclideanSpace_fin
  have hq : B.rank ≤ m := by
    rw [show B = _ from polar_edm o z]
    exact (gram_bound _).trans_eq finrank_euclideanSpace_fin
  have h := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  rw [← Matrix.mulVecLin_add] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  change (A+B).rank ≤ d+m
  unfold Matrix.rank at *
  omega

theorem planar_bridge (o : ι) {p q : ι → Space d} {m : ℕ} (hm : m ≤ 2)
    (z : ι → Space m) (h : ∀ i j, edm q i j ≤ edm z i j ∧ edm z i j ≤ edm p i j) :
    Relation.ReflTransGen (link o) (embed ∘ p) (embed ∘ q) := by
  have hd : Module.finrank ℝ (Plus d) = d+2 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space 2)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨L⟩ := fit (m := m) (E := Plus d) (by omega)
  let R := L ∘ z
  have he : edm R = edm z := by
    funext i j
    simp only [edm,R,Function.comp_apply,← map_sub,L.norm_map]
  have hs (s : ι → Space d) : joint o (embed ∘ s) R ≤ d+2 := by
    rw [joint,he,edm_embed]
    exact (joint_span_bound_aux o s z).trans (Nat.add_le_add_left hm _)
  have hp : link o (embed ∘ p) R := by
    refine ⟨fun i j => ?_,hs p⟩
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_eq_norm]
    change edm R i j ≤ edm (embed ∘ p) i j
    rw [he,edm_embed]
    exact (h i j).2
  have hq : link o R (embed ∘ q) := by
    refine ⟨fun i j => ?_,?_⟩
    · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      simp only [dist_eq_norm]
      change edm (embed ∘ q) i j ≤ edm R i j
      rw [he,edm_embed]
      exact (h i j).1
    · rw [joint,add_comm]
      exact hs q
  exact (Relation.ReflTransGen.single hp).tail hq

end Soft

end KneserPoulsenHigherLiftSystems
