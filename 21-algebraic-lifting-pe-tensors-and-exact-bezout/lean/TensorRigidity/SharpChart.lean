import TensorRigidity.SharpSystem
import TensorRigidity.SharpKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Sharp

open Matrix Finset

open Pencil Minor

variable {K F m J E : Type} [Field K] [Field F] [Algebra K F]
    [Fintype m] [Fintype J] [DecidableEq m] [DecidableEq J] [Nonempty J] [Fintype E]
    {p e s : ℕ} [ExpChar K p]

/-- Encode a whole chart using only s scalar parameters. The right-hand side
and the coefficient matrix depend affinely on those parameters. -/
theorem chart_rational [Infinite F] [ExpChar F p]
    (hp : p.Prime) (he : 0 < e) (hd : Fintype.card (Option J) = p ^ e)
    (U : (m → K) →ₗ[K] Matrix m (J → m) K) (B : Matrix m (J → m) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, CommonSupport (U y + B))
    (δ : (J → m) → Derivation K F F) (c : (J → m) → F)
    (hc : ∀ i j, δ i (c j) = if i = j then 1 else 0)
    (y : m → E → K) (L : ℕ) (hy : stage y ^ L = ⊤)
    (D : Matrix (J → m) (Fin s) K) (P : Matrix (Fin s) m K) (v : Fin s → K)
    (hP : ∀ t, P * ((U (fun i => y i t) + B) * D) = 1)
    (hD : ∀ t, (U (fun i => y i t) + B) * D * P * (U (fun i => y i t) + B) =
      U (fun i => y i t) + B)
    (hv : ∀ t, P.map (iterateFrobenius K p e) *ᵥ (fun i => y i t) = v) :
    Fintype.card E ≤ (s + Fintype.card m * L).choose s := by
  let g := algebraMap K F
  let M (t : E) := U (fun i => y i t) + B
  let Q (t : E) := 1 - D * P * M t
  let z (j : Fin s) (t : E) := ((P * M t).map g *ᵥ c) j
  let w (t : E) := (Q t).map g *ᵥ c
  have hw (j : J → m) : (fun t => w t j) ∈ stage z := by
    have h (t : E) : w t = c - D.map g *ᵥ (fun k => z k t) := by
      change (1 - D * P * M t).map g *ᵥ c = c - D.map g *ᵥ ((P * M t).map g *ᵥ c)
      rw [Matrix.map_sub g (map_sub g), Matrix.map_one g (map_zero _) (map_one _),
        sub_mulVec, one_mulVec, mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc]
    simp_rw [h]
    exact (stage z).sub_mem (const_stage z (c j))
      (vector_stage z (fun t k => z k t) (coord_stage z) (D.map g) j)
  let P₀ := (P.map (iterateFrobenius K p e)).map g
  let A (t : E) := (linearSystem U g (w t)).fromRows P₀
  let b (t : E) := Sum.elim (-(B.map g *ᵥ w t)) (g ∘ v)
  rw [← Fintype.card_fin s]
  refine rectangular_count g y z L hy A b ?_ ?_ ?_ ?_
  · intro i j
    cases i with
    | inl i => exact vector_stage z w hw ((U (Pi.single j 1)).map g) i
    | inr i => exact const_stage z (P₀ i j)
  · intro i
    cases i with
    | inl i => exact (stage z).neg_mem (vector_stage z w hw (B.map g) i)
    | inr i => exact const_stage z (g (v i))
  · intro t h hk
    unfold A at hk
    rw [fromRows_mulVec] at hk
    have hk₁ : linearSystem U g (w t) *ᵥ h = 0 := funext fun i => congrFun hk (Sum.inl i)
    have hk₂ : P₀ *ᵥ h = 0 := funext fun i => congrFun hk (Sum.inr i)
    unfold w at hk₁
    rw [system_project] at hk₁
    exact sharp_kernel hp he hd U B hf _ (hs _) D P (hP t) (hD t) δ c hc h hk₁ hk₂
  · intro t
    have hM : (M t).map g *ᵥ w t = 0 := by
      have h : M t * Q t = 0 := by
        unfold Q
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          show M t * D * P * M t = M t from hD t, sub_self]
      unfold w
      rw [mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_zero g (map_zero _), zero_mulVec]
    have h₁ : linearSystem U g (w t) *ᵥ (fun i => g (y i t)) = -(B.map g *ᵥ w t) := by
      unfold M at hM
      rw [Matrix.map_add g (map_add g), add_mulVec] at hM
      rw [system_ground]
      exact eq_neg_of_add_eq_zero_left hM
    have h₂ : P₀ *ᵥ (fun i => g (y i t)) = g ∘ v := by
      funext i
      exact (g.map_mulVec _ _ i).symm.trans (congrArg (fun x => g (x i)) (hv t))
    unfold A b
    rw [fromRows_mulVec,h₁,h₂]

end TensorRigidity.Sharp
