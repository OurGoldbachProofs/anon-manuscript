import LogRankSignedRectangleAndTensorSystems.LrsSKronecker
import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y U V : Type} {M : Matrix X Y ℝ} {N : Matrix U V ℝ} {m n : ℕ}

theorem tile_preimage (a : Set X) (b : Set Y) (f : U → X) (g : V → Y) (u : U) (v : V) :
    tile (f ⁻¹' a) (g ⁻¹' b) u v = tile a b (f u) (g v) := by
  classical
  simp [tile_apply, bit, Set.indicator]

theorem signed_restrict (h : HasSignedTiles M m) (f : U → X) (g : V → Y) :
    HasSignedTiles (M.submatrix f g) m := by
  obtain ⟨a,b,s,hs,e⟩ := h
  refine ⟨fun i => f ⁻¹' a i, fun i => g ⁻¹' b i, s, hs, ?_⟩
  rw [e]
  ext u v
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply, tile_preimage]

theorem positive_restrict (h : HasSumTiles M m) (f : U → X) (g : V → Y) :
    HasSumTiles (M.submatrix f g) m := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨fun i => f ⁻¹' a i, fun i => g ⁻¹' b i, ?_⟩
  rw [e]
  ext u v
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, tile_preimage]

theorem bit_prod_set (a : Set X) (c : Set U) (x : X) (u : U) :
    bit (a ×ˢ c) (x,u) = bit a x * bit c u := by
  by_cases ha : x ∈ a <;> by_cases hc : u ∈ c <;>
    simp [bit, Set.indicator, ha, hc]

theorem positive_product (h : HasSumTiles M m) (g : HasSumTiles N n) :
    HasSumTiles (Matrix.kronecker M N) (m * n) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  rw [← show Fintype.card (Fin m × Fin n) = m * n by simp]
  apply sumTiles_of_family (fun i => a i.1 ×ˢ c i.2) (fun i => b i.1 ×ˢ d i.2)
  rw [e,f]
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [Matrix.kronecker, Matrix.kronecker_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, tile_apply, bit_prod_set]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem signed_product (h : HasSignedTiles M m) (g : HasSignedTiles N n) :
    HasSignedTiles (Matrix.kronecker M N) (m * n) := by
  obtain ⟨a,b,s,hs,e⟩ := h
  obtain ⟨c,d,t,ht,f⟩ := g
  rw [← show Fintype.card (Fin m × Fin n) = m * n by simp]
  apply signedTiles_of_family (fun i => a i.1 ×ˢ c i.2) (fun i => b i.1 ×ˢ d i.2)
    (fun i => s i.1 * t i.2)
  · rintro ⟨i,j⟩
    rcases hs i with h1|h1 <;> rcases ht j with h2|h2 <;> simp [h1,h2]
  · rw [e,f]
    ext ⟨x,u⟩ ⟨y,v⟩
    simp only [Matrix.kronecker, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      tile_apply, bit_prod_set]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem nrr_submultiplicative [Fintype X] [Fintype U] (h : Binary M) (g : Binary N) :
    nrr (Matrix.kronecker M N) ≤ nrr M * nrr N :=
  nrr_le (positive_product (nrr_spec h) (nrr_spec g))

theorem srr_submultiplicative [Fintype X] [Fintype U] (h : Binary M) (g : Binary N) :
    srr (Matrix.kronecker M N) ≤ srr M * srr N :=
  srr_le (signed_product (srr_spec h) (srr_spec g))

end LogRankSignedRectangleAndTensorSystems
