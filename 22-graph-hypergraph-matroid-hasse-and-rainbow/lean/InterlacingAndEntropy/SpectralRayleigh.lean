module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

/-- Coordinates in an orthonormal basis in decreasing eigenvalue order. -/
def coords (hA : A.IsHermitian) : (V → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card V) → ℝ) :=
  let e := ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).repr
  ((WithLp.linearEquiv 2 ℝ _).symm.trans e.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ _)

theorem coords_dot (hA : A.IsHermitian) (x y : V → ℝ) :
    coords hA x ⬝ᵥ coords hA y = x ⬝ᵥ y := by
  let e := ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).repr
  have h := e.inner_map_map (toLp 2 y) (toLp 2 x)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  exact h

theorem coords_mulVec (hA : A.IsHermitian) (x : V → ℝ) (i : Fin (Fintype.card V)) :
    coords hA (A *ᵥ x) i = hA.eigenvalues₀ i * coords hA x i := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace (toLp 2 x) i
  simpa only [toLpLin_apply, ofLp_toLp, RCLike.ofReal_real_eq_id, id_eq] using! h

theorem rayleigh_sum (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues₀ i * (coords hA x i)^2 := by
  rw [← coords_dot hA]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [coords_mulVec]
  ring

theorem rayleigh_mass (hA : A.IsHermitian) (x : V → ℝ) (c : ℝ) :
    c * (x ⬝ᵥ x) = ∑ i, c * (coords hA x i)^2 := by
  rw [← coords_dot hA]
  simp only [dotProduct, mul_sum, sq]

theorem rayleigh_le (hA : A.IsHermitian) (x : V → ℝ) (c : ℝ)
    (h : ∀ i, coords hA x i ≠ 0 → hA.eigenvalues₀ i ≤ c) :
    x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  rw [rayleigh_sum hA, rayleigh_mass hA]
  apply sum_le_sum
  intro i _
  by_cases hi : coords hA x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem le_rayleigh (hA : A.IsHermitian) (x : V → ℝ) (c : ℝ)
    (h : ∀ i, coords hA x i ≠ 0 → c ≤ hA.eigenvalues₀ i) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [rayleigh_sum hA, rayleigh_mass hA]
  apply sum_le_sum
  intro i _
  by_cases hi : coords hA x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

omit [DecidableEq V] in
theorem mass_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- Inclusion of selected coordinates, extended by zero. -/
def inc (e : W ↪ V) : Matrix V W ℝ := (1 : Matrix V V ℝ).submatrix id e

omit [Fintype W] [DecidableEq W] in
theorem inc_submatrix (A : Matrix V V ℝ) (e : W ↪ V) :
    (inc e)ᵀ * (A * inc e) = A.submatrix e e := by
  unfold inc
  rw [transpose_submatrix, transpose_one, ← submatrix_id_id A,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_id_id]

theorem inc_dot (e : W ↪ V) (x y : W → ℝ) :
    (inc e *ᵥ x) ⬝ᵥ (inc e *ᵥ y) = x ⬝ᵥ y := by
  have h := inc_submatrix (1 : Matrix V V ℝ) e
  rw [Matrix.one_mul, submatrix_one _ e.injective] at h
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

omit [DecidableEq W] in
theorem inc_form (A : Matrix V V ℝ) (e : W ↪ V) (x : W → ℝ) :
    (inc e *ᵥ x) ⬝ᵥ A *ᵥ (inc e *ᵥ x) = x ⬝ᵥ (A.submatrix e e) *ᵥ x := by
  rw [← inc_submatrix, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
      dotProduct_comm (inc e *ᵥ x), dotProduct_comm x, dotProduct_mulVec]

omit [DecidableEq W] in
/-- A simultaneous homogeneous system with fewer rows than columns. -/
theorem two_kernels {I J : Type} [Fintype I] [Fintype J]
    (f : (W → ℝ) →ₗ[ℝ] I → ℝ) (g : (W → ℝ) →ₗ[ℝ] J → ℝ)
    (h : Fintype.card I + Fintype.card J < Fintype.card W) :
    ∃ x, x ≠ 0 ∧ f x = 0 ∧ g x = 0 := by
  have hk : (f.prod g).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [finrank_prod, finrank_pi] using h)
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x, hne, congrArg Prod.fst (LinearMap.mem_ker.mp hx),
    congrArg Prod.snd (LinearMap.mem_ker.mp hx)⟩


omit [DecidableEq W] in
/-- A free vector of dimension m can satisfy i prefix and m-i-1 suffix constraints. -/
theorem spectral_compare {U : Type} [Fintype U] [DecidableEq U] {B : Matrix U U ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : (W → ℝ) →ₗ[ℝ] V → ℝ) (g : (W → ℝ) →ₗ[ℝ] U → ℝ)
    (hf : ∀ x, f x ⬝ᵥ f x = x ⬝ᵥ x)
    (hg : ∀ x, g x ⬝ᵥ g x = x ⬝ᵥ x)
    (he : ∀ x, f x ⬝ᵥ A *ᵥ f x = g x ⬝ᵥ B *ᵥ g x)
    (i : Fin (Fintype.card V)) (j : Fin (Fintype.card U))
    (h : i.val + (Fintype.card U - 1 - j.val) < Fintype.card W) :
    hB.eigenvalues₀ j ≤ hA.eigenvalues₀ i := by
  let P : (W → ℝ) →ₗ[ℝ] (↥(Iio i) → ℝ) := LinearMap.pi fun k =>
    (LinearMap.proj k.val).comp ((coords hA).toLinearMap.comp f)
  let Q : (W → ℝ) →ₗ[ℝ] (↥(Ioi j) → ℝ) := LinearMap.pi fun k =>
    (LinearMap.proj k.val).comp ((coords hB).toLinearMap.comp g)
  obtain ⟨x, hx, hp, hq⟩ := two_kernels P Q
    (by rw [Fintype.card_coe, Fintype.card_coe, Fin.card_Iio, Fin.card_Ioi]; exact h)
  have upper := rayleigh_le hA (f x) (hA.eigenvalues₀ i) (by
    intro k hk
    apply hA.eigenvalues₀_antitone
    exact le_of_not_gt fun hc => hk (congrFun hp ⟨k, mem_Iio.mpr hc⟩))
  have lower := le_rayleigh hB (g x) (hB.eigenvalues₀ j) (by
    intro k hk
    apply hB.eigenvalues₀_antitone
    exact le_of_not_gt fun hc => hk (congrFun hq ⟨k, mem_Ioi.mpr hc⟩))
  rw [he, hf] at upper
  rw [hg] at lower
  exact le_of_mul_le_mul_right (lower.trans upper) (mass_pos hx)

/-- Cauchy interlacing for a principal submatrix of any codimension. -/
theorem interlacing (hA : A.IsHermitian) (e : W ↪ V) (i : Fin (Fintype.card W)) :
    let hn := Fintype.card_le_of_injective e e.injective
    let k := Fintype.card V - Fintype.card W
    hA.eigenvalues₀ ⟨i.val + k, by omega⟩ ≤ (hA.submatrix e).eigenvalues₀ i ∧
    (hA.submatrix e).eigenvalues₀ i ≤ hA.eigenvalues₀ ⟨i.val, by omega⟩ := by
  intro hn k
  constructor
  · exact spectral_compare (hA.submatrix e) hA LinearMap.id (inc e).mulVecLin
      (fun _ => rfl) (fun x => inc_dot e x x) (fun x => (inc_form A e x).symm)
      i ⟨i.val + k, by omega⟩ (by dsimp; omega)
  · exact spectral_compare hA (hA.submatrix e) (inc e).mulVecLin LinearMap.id
      (fun x => inc_dot e x x) (fun _ => rfl) (inc_form A e)
      ⟨i.val, by omega⟩ i (by dsimp; omega)

end InterlacingAndEntropy.Spectral
