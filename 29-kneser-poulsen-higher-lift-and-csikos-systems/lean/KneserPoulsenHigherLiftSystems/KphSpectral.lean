import KneserPoulsenHigherLiftSystems.KphSimilarity
import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Transport

variable {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- Finite-dimensional real polar decomposition in the form needed by cell translation. -/
theorem polar_alignment (T : H →ₗ[ℝ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ∃ z : H → H, (∀ x y, inner ℝ (z x) (z y) = inner ℝ (T x) (T y)) ∧
      (∀ x y, inner ℝ x (z y) = inner ℝ y (z x)) ∧
      ∀ x y, ‖z x-z y‖^2 ≤ inner ℝ (x-y) (z x-z y) := by
  let h := LinearMap.isSymmetric_adjoint_comp_self T
  let b := h.eigenvectorBasis rfl
  let c := h.eigenvalues rfl
  let a := fun i => ‖T (b i)‖
  have eig (i) : LinearMap.adjoint T (T (b i)) = c i • b i := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis rfl i
  have sq (i) : a i ^ 2 = c i := by
    unfold a
    rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,eig,
      real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1]
    ring
  let z (x : H) := ∑ i, (a i * inner ℝ (b i) x) • b i
  have coord (i) (x : H) : inner ℝ (b i) (z x) = a i * inner ℝ (b i) x :=
    b.orthonormal.inner_right_sum (fun j => a j * inner ℝ (b j) x) (Finset.mem_univ i)
  refine ⟨z,?_,?_,?_⟩
  · intro x y
    rw [← LinearMap.adjoint_inner_right,← b.sum_inner_mul_inner x,← b.sum_inner_mul_inner (z x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) (z x),coord,coord,LinearMap.adjoint_inner_right,
      ← LinearMap.adjoint_inner_left,eig,real_inner_smul_left,← sq,real_inner_comm (b i) x]
    ring
  · intro x y
    rw [← b.sum_inner_mul_inner x,← b.sum_inner_mul_inner y]
    apply Finset.sum_congr rfl
    intro i _
    rw [coord,coord,real_inner_comm x,real_inner_comm y]
    ring
  · intro x y
    rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner (z x-z y),
      ← b.sum_inner_mul_inner (x-y)]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_comm (b i) (z x-z y),real_inner_comm (b i) (x-y),inner_sub_right,inner_sub_right,
      coord,coord]
    have hl : 0 ≤ a i := norm_nonneg _
    have hu : a i ≤ 1 := (hT _).trans_eq (b.orthonormal.1 i)
    linarith only [mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu))
      (sq_nonneg (inner ℝ (b i) x-inner ℝ (b i) y))]

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem factor_contraction {p q : ι → E}
    (hd : (Matrix.gram ℝ p - Matrix.gram ℝ q).PosSemidef) :
    ∃ (U : Submodule ℝ E) (x : ι → U) (T : U →ₗ[ℝ] E),
      (∀ i, (x i).val = p i) ∧ (∀ i, T (x i) = q i) ∧ ∀ y, ‖T y‖ ≤ ‖y‖ := by
  classical
  let f := Fintype.linearCombination ℝ p
  let g := Fintype.linearCombination ℝ q
  have cmp (v : ι → ℝ) : ‖g v‖ ≤ ‖f v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := hd.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec,dotProduct_sub] at h
    rw [energy,energy]
    exact sub_nonneg.mp h
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have rt (x : LinearMap.range f) : f (s x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  let v (i : ι) : ι → ℝ := Pi.single i (1:ℝ)
  refine ⟨_,fun i => f.rangeRestrict (v i),g.comp s,?_,?_,?_⟩
  · intro i
    change f (v i) = p i
    simp [f,v,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  · intro i
    have h := cmp (s (f.rangeRestrict (v i))-v i)
    rw [map_sub,map_sub,rt,show (f.rangeRestrict (v i)).val = f (v i) by rfl,sub_self,norm_zero] at h
    have hh := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    rw [LinearMap.comp_apply,hh]
    simp [v,g,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  · intro y
    exact (cmp _).trans_eq (congrArg norm (rt y))

theorem psd_supports {p q : ι → E}
    (hd : (Matrix.gram ℝ p - Matrix.gram ℝ q).PosSemidef) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (b : ι → ℝ), Supports p (fun i => L (q i)) b := by
  obtain ⟨U,x,T,hx,ht,hT⟩ := factor_contraction hd
  obtain ⟨z,hz,hs,hl⟩ := polar_alignment T hT
  have he : Matrix.gram ℝ (fun i => (z (x i)).val) = Matrix.gram ℝ q := by
    ext i j
    rw [Matrix.gram_apply,Matrix.gram_apply]
    exact (hz (x i) (x j)).trans (by rw [ht,ht])
  obtain ⟨L,hL⟩ := align_gram he
  refine ⟨L,fun i => inner ℝ (x i-z (x i)) (z (x i)),?_⟩
  intro i j
  simp only [hL,← hx]
  change inner ℝ (x i-z (x i)) (z (x i)) - inner ℝ (x j-z (x j)) (z (x j)) ≤
    2*inner ℝ (x i-z (x i)) (z (x i)-z (x j))
  have k := hl (x i) (x j)
  rw [norm_sub_sq_real,inner_sub_left,inner_sub_right,inner_sub_right,hs (x i) (x j)] at k
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hs (x i) (x j)]
  linarith only [k]

variable [MeasurableSpace E] [BorelSpace E]

theorem psd_volume [Nonempty ι] (o : ι) {p q : ι → E} {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i)
    (hd : (polar o (edm p) - polar o (edm q)).PosSemidef) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume (⋂ i, Metric.closedBall (q i) (r i)) := by
  rw [polar_edm,polar_edm] at hd
  obtain ⟨L,b,hL⟩ := psd_supports hd
  have hp := anchor_vol p o r
  have hq := anchor_vol q o r
  have hrot := rotate_vol (anchor o q) L r
  rw [← hp.1,← hp.2,← hq.1,← hq.2,← hrot.1,← hrot.2]
  exact comparisons _ hr hL

end Transport

end KneserPoulsenHigherLiftSystems
