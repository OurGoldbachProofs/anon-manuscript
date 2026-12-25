import TensorRigidity.MinorFull
import TensorRigidity.SeparateProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open MvPolynomial

variable {K ι τ : Type*} [Field K] [Fintype ι] [Fintype τ]

/-- A first flattening with its second index separated from the remaining
tail. The tail polynomials need not be distinct monomials. -/
def Form (M : Matrix ι (ι × τ) K) (g : τ → MvPolynomial ι K) (w : ι → K) (d : ℕ) : Prop :=
  ∑ i, ∑ j, ∑ t, C (M i (j,t)) * X i * X j * g t = (∑ i, C (w i) * X i) ^ d

theorem form_support (M : Matrix ι (ι × τ) K) (g : τ → MvPolynomial ι K)
    (w : ι → K) (d : ℕ) (h : Form M g w d) :
    w ∈ Submodule.span K (Set.range M.col) := by
  classical
  by_contra hw
  obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem hw
  let x := fun i => l (Pi.basisFun K ι i)
  have hx (v : ι → K) : ∑ i, v i * x i = l v := by
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, x] using
      congrArg l ((Pi.basisFun K ι).sum_repr v)
  have ht (j : ι) (t : τ) : ∑ i, M i (j,t) * x i = 0 :=
    (hx (M.col (j,t))).trans (hk (Submodule.subset_span ⟨(j,t), rfl⟩))
  unfold Form at h
  have he := congrArg (eval x) h
  simp only [map_sum, map_mul, eval_C, eval_X, map_pow, hx w] at he
  apply pow_ne_zero d hl
  rw [← he, sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  rw [← sum_mul, ← sum_mul, ht, zero_mul, zero_mul]

theorem substitute_quad {σ : Type*} [Fintype σ] (Y : Matrix ι σ K)
    (x : ι → MvPolynomial σ K) (hx : x ᵥ* Y.map C = X) (B : Matrix σ σ K) :
    eval₂Hom C x (quad (Y * B * Y.transpose)) = quad B := by
  have he (D : Matrix ι ι K) : eval₂Hom C x (quad D) = x ⬝ᵥ (D.map C *ᵥ x) := by
    rw [← pair_dot]
    simp only [quad, pair, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', mul_assoc]
  have ht : Y.transpose.map (C : K →+* MvPolynomial σ K) = (Y.map C).transpose := rfl
  rw [he, Matrix.map_mul, Matrix.map_mul, ht, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_transpose, dotProduct_mulVec, hx, ← pair_dot]
  simp only [pair, quad, mul_assoc]

theorem core_quad_sum (M : Matrix ι (ι × τ) K) (g : τ → MvPolynomial ι K)
    {b : ℕ} (D : Fin b → Matrix ι ι K) (Z : Matrix (Fin b) τ K)
    (hM : ∀ i j t, M i (j,t) = ∑ k, D k i j * Z k t) :
    ∑ i, ∑ j, ∑ t, C (M i (j,t)) * X i * X j * g t =
    ∑ k, quad (D k) * (∑ t, C (Z k t) * g t) := by
  simp only [hM, map_sum, map_mul, Finset.sum_mul, quad]
  simp only [Finset.mul_sum]
  symm
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring

/-- Project the formal identity onto the support and retain a polynomial
certificate without enumerating all core tensor entries. -/
theorem core_power (M : Matrix ι (ι × τ) K) (g : τ → MvPolynomial ι K)
    (w : ι → K) (d : ℕ) (h : Form M g w d) {s b : ℕ}
    (Y : Matrix ι (Fin s) K) (u : Fin s) (hY : LinearIndependent K Y.col) (hw : Y.col u = w)
    (B : Fin b → Matrix (Fin s) (Fin s) K) (Z : Matrix (Fin b) τ K)
    (hM : ∀ i j t, M i (j,t) = ∑ k, (Y * B k * Y.transpose) i j * Z k t) :
    X u ^ d ∈ Ideal.span (Set.range (quad ∘ B)) := by
  obtain ⟨P, hp⟩ := Separate.matrix_left_inverse Y hY
  let x : ι → MvPolynomial (Fin s) K := (P.map C).transpose *ᵥ X
  have hx : x ᵥ* Y.map C = X := by
    rw [show x = _ from rfl, vecMul_mulVec, transpose_transpose, ← Matrix.map_mul,
      hp, Matrix.map_one C (map_zero C) (map_one C), vecMul_one]
  have he : eval₂Hom C x (∑ i, C (w i) * X i) = X u := by
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', ← hw]
    exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans (congrFun hx u)
  unfold Form at h
  rw [core_quad_sum M g (fun k => Y * B k * Y.transpose) Z hM] at h
  have hh := congrArg (eval₂Hom C x) h
  rw [map_pow, he] at hh
  rw [← hh, map_sum]
  apply Ideal.sum_mem
  intro k _
  rw [map_mul, substitute_quad Y x hx]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)

end TensorRigidity.Minor
