import KneserPoulsenHigherLiftSystems.KphDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem align_maps {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f g : V →ₗ[ℝ] E) (h : ∀ x, ‖f x‖ = ‖g x‖) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x, L (g x) = f x := by
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have he (x : LinearMap.range g) : g (s x) = x.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun hs x)
  let j : LinearMap.range g →ₗᵢ[ℝ] E :=
    { toLinearMap := f.comp s
      norm_map' := fun x => (h (s x)).trans (congrArg norm (he x)) }
  refine ⟨j.extend.toLinearIsometryEquiv rfl,?_⟩
  intro x
  let u := g.rangeRestrict x
  change j.extend u.val = f x
  rw [j.extend_apply]
  change f (s u) = f x
  have hz : g (s u) = g x := he u
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,h,map_sub,hz,sub_self,norm_zero]

omit [FiniteDimensional ℝ E] in
theorem energy (p : ι → E) (x : ι → ℝ) :
    ‖Fintype.linearCombination ℝ p x‖^2 =
      dotProduct (star x) ((Matrix.gram ℝ p).mulVec x) := by
  rw [Matrix.star_dotProduct_gram_mulVec,real_inner_self_eq_norm_sq,
    Fintype.linearCombination_apply]

theorem align_gram {p q : ι → E} (h : Matrix.gram ℝ p = Matrix.gram ℝ q) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (q i) = p i := by
  classical
  obtain ⟨L,hL⟩ := align_maps (Fintype.linearCombination ℝ p)
    (Fintype.linearCombination ℝ q) (fun x => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [energy,energy,h])
  refine ⟨L,fun i => ?_⟩
  simpa [Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using
    hL (Pi.single i (1:ℝ))

/-- Align the two synthesis maps on the entire kernel of the Gram difference. -/
theorem align_defect (p q : ι → E) :
    ∃ L : E ≃ₗᵢ[ℝ] E, Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i => p i - L (q i))) ≤
        (Matrix.gram ℝ p - Matrix.gram ℝ q).rank := by
  let A := Matrix.gram ℝ p - Matrix.gram ℝ q
  let K := LinearMap.ker A.mulVecLin
  let f := Fintype.linearCombination ℝ p
  let g := Fintype.linearCombination ℝ q
  have h (x : K) : ‖(f.comp K.subtype) x‖ = ‖(g.comp K.subtype) x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖f x.val‖^2 = ‖g x.val‖^2
    have hx : (Matrix.gram ℝ p - Matrix.gram ℝ q).mulVec x.val = 0 := x.property
    rw [Matrix.sub_mulVec,sub_eq_zero] at hx
    unfold f g
    rw [energy,energy,hx]
  obtain ⟨L,hL⟩ := align_maps _ _ h
  let v (i : ι) := p i - L (q i)
  have hk : K ≤ LinearMap.ker (Fintype.linearCombination ℝ v) := by
    intro x hx
    have ha : L (g x) = f x := hL ⟨x,hx⟩
    simp only [g,f,Fintype.linearCombination_apply,map_sum,map_smul] at ha
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
    simp only [v,smul_sub,Finset.sum_sub_distrib,ha,sub_self]
  refine ⟨L,?_⟩
  change Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ A.rank
  rw [← Fintype.range_linearCombination,Matrix.rank]
  have hn := Submodule.finrank_mono hk
  have h1 := (Fintype.linearCombination ℝ v).finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  unfold K at hn
  omega

theorem align_similarity (o : ι) {p q : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (q i - q o) = c • (p i - p o) := by
  have he : edm (fun i => c • p i) = edm q := by
    funext i j
    simp only [edm,← smul_sub,norm_smul,Real.norm_of_nonneg hc,← dist_eq_norm,h]
  have hg := congrArg (polar o) he
  rw [polar_edm,polar_edm] at hg
  obtain ⟨L,hL⟩ := align_gram hg
  exact ⟨L,fun i => by simpa only [anchor,smul_sub] using hL i⟩

end KneserPoulsenHigherLiftSystems
