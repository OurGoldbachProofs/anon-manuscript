import KneserPoulsenHigherLiftSystems.KphMotion
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Minimal

def scale (c θ : ℝ) :=
  if c = 0 then Real.sin θ else if c = 1 then Real.cos θ else
    Real.sqrt (Real.cos θ^2 * c + Real.sin θ^2 * (1-c))

theorem scale_sq {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (θ : ℝ) :
    scale c θ ^ 2 = Real.cos θ^2 * c + Real.sin θ^2 * (1-c) := by
  unfold scale
  split
  · rename_i h
    simp [h]
  split
  · rename_i _ h
    simp [h]
  exact Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) hc.1)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc.2)))

theorem scale_smooth {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ContDiff ℝ n (scale c) := by
  unfold scale
  by_cases hz : c = 0
  · simp only [hz,↓reduceIte]
    exact Real.contDiff_sin
  by_cases ho : c = 1
  · simp only [ite_eq_right hz,ite_eq_left ho]
    exact Real.contDiff_cos
  simp only [ite_eq_right hz,ite_eq_right ho]
  apply ContDiff.sqrt (by fun_prop)
  intro θ
  have h1 : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hz)
  have h2 : 0 < 1-c := sub_pos.mpr (lt_of_le_of_ne hc.2 ho)
  have h := Real.cos_sq_add_sin_sq θ
  by_cases h0 : Real.sin θ = 0
  · simp only [h0,ne_eq] at h ⊢
    nlinarith
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h1.le)
    (mul_pos (sq_pos_of_ne_zero h0) h2)).ne'

variable {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

theorem diagonalize (T : H →ₗ[ℝ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ∃ z : ℝ → H → H, (∀ x (n : ℕ), ContDiff ℝ n (fun θ => z θ x)) ∧
      ∀ θ x y, ‖z θ x-z θ y‖^2 =
        Real.cos θ^2 * ‖T (x-y)‖^2 + Real.sin θ^2 * (‖x-y‖^2 - ‖T (x-y)‖^2) := by
  let h := LinearMap.isSymmetric_adjoint_comp_self T
  let b := h.eigenvectorBasis rfl
  let c := h.eigenvalues rfl
  have eig (i) : LinearMap.adjoint T (T (b i)) = c i • b i := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis rfl i
  have spec (i) : c i ∈ Set.Icc (0:ℝ) 1 := by
    have ht : ‖T (b i)‖^2 = c i := by
      rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,eig,
        real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1]
      ring
    rw [← ht]
    exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((hT _).trans_eq (b.orthonormal.1 i))⟩
  let z (θ : ℝ) (x : H) := ∑ i, (scale (c i) θ * inner ℝ (b i) x) • b i
  have coord θ i x : inner ℝ (b i) (z θ x) = scale (c i) θ * inner ℝ (b i) x :=
    b.orthonormal.inner_right_sum (fun j => scale (c j) θ * inner ℝ (b j) x)
      (Finset.mem_univ i)
  refine ⟨z,?_,?_⟩
  · intro x n
    exact ContDiff.sum fun i _ => ((scale_smooth (spec i) n).mul contDiff_const).smul contDiff_const
  intro θ x y
  simp only [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right]
  rw [← b.sum_inner_mul_inner (z θ x-z θ y),← b.sum_inner_mul_inner (x-y) (x-y),
    ← b.sum_inner_mul_inner (x-y) (LinearMap.adjoint T _)]
  conv_rhs => rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) (z θ x-z θ y),real_inner_comm (b i) (x-y),
    LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left,eig,real_inner_smul_left,
    inner_sub_right,inner_sub_right,coord,coord]
  linear_combination (inner ℝ (b i) x-inner ℝ (b i) y)^2 * scale_sq (spec i) θ

/-- A single global smooth realization, in exactly the rank needed at every interior time. -/
theorem smooth_minimal {ι : Type*} [Fintype ι] (o : ι) (p q : ι → E) :
    ∃ z : ℝ → ι → EuclideanSpace ℝ (Fin (joint o p q)),
      (∀ i (n : ℕ), ContDiff ℝ n (fun θ => z θ i)) ∧
      (∀ θ, edm (z θ) = mixTable p q (Real.sin θ^2)) ∧
      (∀ i j, dist (q i) (q j) ≤ dist (p i) (p j) →
        AntitoneOn (fun θ => dist (z θ i) (z θ j)) (Set.Icc 0 (Real.pi/2))) := by
  let v (i : ι) : WithLp 2 (E × E) := WithLp.toLp 2 (anchor o p i,anchor o q i)
  let U := Submodule.span ℝ (Set.range v)
  let x (i : ι) : U := ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hr : joint o p q = Module.finrank ℝ U := by
    have hg : Matrix.gram ℝ v =
        Matrix.gram ℝ (anchor o p) + Matrix.gram ℝ (anchor o q) := by
      ext i j
      rw [Matrix.gram_apply,WithLp.prod_inner_apply]
      rfl
    rw [joint,polar_edm,polar_edm,← hg,gram_rank]
  let T := (WithLp.fstₗ 2 ℝ E E).comp U.subtype
  have hl (w : U) : ‖T w‖ ≤ ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖w.val.fst‖^2 ≤ ‖w.val‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨g,hg,hm⟩ := diagonalize T hl
  let L := (stdOrthonormalBasis ℝ U).repr
  let z (θ : ℝ) (i : ι) := L (g θ (x i))
  have hz (θ : ℝ) : edm (z θ) = mixTable p q (Real.sin θ^2) := by
    funext i j
    unfold edm z
    rw [← map_sub,L.norm_map,hm]
    have a : T (x i-x j) = p i-p j := by
      change (p i-p o)-(p j-p o) = _
      rw [sub_sub_sub_cancel_right]
    have b : ‖x i-x j‖^2 = ‖p i-p j‖^2 + ‖q i-q j‖^2 := by
      change ‖v i-v j‖^2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [v,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
        anchor,sub_sub_sub_cancel_right]
    rw [a,b,add_sub_cancel_left,show Real.cos θ^2 = 1-Real.sin θ^2 by
      linarith only [Real.sin_sq_add_cos_sq θ]]
    rfl
  rw [hr]
  refine ⟨z,fun i n => L.toContinuousLinearEquiv.contDiff.comp (hg (x i) n),hz,?_⟩
  intro i j hc s hs t ht hst
  have hπ := Real.pi_pos
  have h := Real.strictMonoOn_sin.monotoneOn
    (show s ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hs.1],hs.2⟩)
    (show t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ht.1],ht.2⟩) hst
  have hd := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])) h 2
  have hq : edm q i j ≤ edm p i j := by
    simp only [edm,← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hc
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm]
  change edm (z t) i j ≤ edm (z s) i j
  rw [hz,hz]
  unfold mixTable
  linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hq)]

end Minimal

end KneserPoulsenHigherLiftSystems
