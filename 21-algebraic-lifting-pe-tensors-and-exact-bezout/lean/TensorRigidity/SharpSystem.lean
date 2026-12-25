import TensorRigidity.SharpField
import TensorRigidity.Rational

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Sharp

open Matrix Finset

open Minor

variable {K F E ι σ τ r : Type} [Field K] [Field F] [Fintype ι] [Fintype τ]


theorem vector_stage (z : σ → E → F) (v : E → τ → F)
    (hv : ∀ j, (fun t => v t j) ∈ stage z)
    (P : Matrix r τ F) (i : r) : (fun t => (P *ᵥ v t) i) ∈ stage z := by
  have h : (fun t => (P *ᵥ v t) i) = ∑ j, (P i j) • fun t => v t j := by
    funext t
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)

theorem const_stage (z : σ → E → F) (a : F) : (fun _ => a) ∈ stage z := by
  simpa only [Pi.smul_def, Pi.one_def, smul_eq_mul, mul_one] using
    (stage z).smul_mem a (one_stage z)

theorem rectangular_count [Fintype σ] [Fintype E] [Fintype r] [Infinite F] [DecidableEq ι] (g : K →+* F)
    (y : ι → E → K) (z : σ → E → F) (L : ℕ) (hy : stage y ^ L = ⊤)
    (A : E → Matrix r ι F) (b : E → r → F)
    (hA : ∀ i j, (fun t => A t i j) ∈ stage z)
    (hb : ∀ i, (fun t => b t i) ∈ stage z)
    (hd : ∀ t x, A t *ᵥ x = 0 → x = 0)
    (he : ∀ t, A t *ᵥ (fun i => g (y i t)) = b t) :
    Fintype.card E ≤ (Fintype.card σ + Fintype.card ι * L).choose (Fintype.card σ) := by
  obtain ⟨P,hP⟩ := compress_rows A hd
  refine cramer_count g y z L hy (fun t => P * A t) (fun t => P *ᵥ b t) ?_
    (vector_stage z b hb P) hP ?_
  · intro i j
    exact vector_stage z (fun t k => A t k j) (fun k => hA k j) P i
  · intro t
    rw [← mulVec_mulVec, he]

def linearSystem (U : (ι → K) →ₗ[K] Matrix ι τ K)
    (g : K →+* F) (w : τ → F) [DecidableEq ι] : Matrix ι ι F :=
  Matrix.of fun i j => (((U (Pi.single j 1)).map g) *ᵥ w) i

variable [DecidableEq ι]

theorem system_apply (U : (ι → K) →ₗ[K] Matrix ι τ K)
    (g : K →+* F) (w : τ → F) (h : ι → F) :
    linearSystem U g w *ᵥ h = (∑ i, h i • (U (Pi.single i 1)).map g) *ᵥ w := by
  rw [sum_mulVec]
  funext i
  simp only [mulVec, dotProduct, linearSystem, Matrix.of_apply, Finset.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, Finset.mul_sum]

theorem system_ground (U : (ι → K) →ₗ[K] Matrix ι τ K) (g : K →+* F)
    (w : τ → F) (y : ι → K) :
    linearSystem U g w *ᵥ (fun i => g (y i)) = (U y).map g *ᵥ w := by
  have hy : ∑ i, y i • Pi.single i (1 : K) = y := by
    ext i
    simp [Pi.single_apply]
  have he : (∑ i, g (y i) • (U (Pi.single i 1)).map g) = (U y).map g := by
    conv_rhs => rw [← hy, map_sum]
    ext i j
    simp [Matrix.sum_apply, map_smul]
  rw [system_apply, he]


theorem system_project (U : (ι → K) →ₗ[K] Matrix ι τ K) (g : K →+* F)
    (c : τ → F) (h : ι → F) (Q : Matrix τ τ K) :
    linearSystem U g (Q.map g *ᵥ c) *ᵥ h =
      (∑ i, h i • ((U (Pi.single i 1) * Q).map g)) *ᵥ c := by
  rw [system_apply, mulVec_mulVec, Matrix.sum_mul]
  simp only [Matrix.map_mul, Matrix.smul_mul]

end TensorRigidity.Sharp
