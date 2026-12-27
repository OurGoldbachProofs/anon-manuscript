module

public import InterlacingAndEntropy.SpectralBoundary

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

/-- The Rayleigh quotient on the orthogonal complement of a top eigenvector. -/
theorem second_rayleigh (hA : A.IsHermitian) (hn : 1 < Fintype.card V)
    (x : V → ℝ) (hx : x ≠ 0) (h : coords hA x ⟨0, by omega⟩ = 0) {c : ℝ}
    (hc : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) :
    c ≤ hA.eigenvalues₀ ⟨1, hn⟩ := by
  apply le_of_mul_le_mul_right _ (mass_pos hx)
  refine hc.trans (rayleigh_le hA x _ ?_)
  intro i hi
  apply hA.eigenvalues₀_antitone
  by_contra! hh
  have hi' : i = ⟨0, by omega⟩ := Fin.ext (by change i.val < 1 at hh; change i.val = 0; omega)
  exact hi (hi' ▸ h)

/-- Two test functions whose mixed terms vanish in both forms. -/
theorem second_two_vectors (hA : A.IsHermitian) (hn : 1 < Fintype.card V)
    (x y : V → ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : x ⬝ᵥ y = 0) (ha : x ⬝ᵥ A *ᵥ y = 0)
    {c : ℝ} (hx' : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x)
    (hy' : c * (y ⬝ᵥ y) ≤ y ⬝ᵥ A *ᵥ y) :
    c ≤ hA.eigenvalues₀ ⟨1, hn⟩ := by
  let i : Fin (Fintype.card V) := ⟨0, by omega⟩
  let a := coords hA x i
  let b := coords hA y i
  by_cases h : a = 0
  · exact second_rayleigh hA hn x hx h hx'
  let z := a • y - b • x
  have hne : z ≠ 0 := by
    intro hz
    have ht := congrArg (fun w : V → ℝ => w ⬝ᵥ y) hz
    simp only [z, sub_dotProduct, smul_dotProduct, ho, smul_eq_mul, mul_zero, sub_zero,
      zero_dotProduct] at ht
    exact (mul_ne_zero h (mass_pos hy).ne') ht
  have hz : coords hA z i = 0 := by
    simp only [z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    ring
  have ho' := (dotProduct_comm y x).trans ho
  have ha' : y ⬝ᵥ A *ᵥ x = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.isSymm.eq, dotProduct_comm, ha]
  apply second_rayleigh hA hn z hne hz
  simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, ho, ho', ha, ha', smul_eq_mul, mul_zero]
  linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg b),
    mul_le_mul_of_nonneg_left hy' (sq_nonneg a)]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem radial_ne (u : V) {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    radial G u r m ≠ 0 := by
  have hr0 : 0 < r := by linarith
  exact fun h => (pow_ne_zero m hr0.ne') (by
    simpa [radial, level] using congrFun h u)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem separated (hc : G.Connected) {u v x y : V} {m : ℕ}
    (huv : 2 * (m+1) + 2 ≤ G.dist u v) (hxy : G.dist x y ≤ 1)
    {r : ℝ} (hx : radial G u r m x ≠ 0) : radial G v r m y = 0 := by
  have hx' : G.dist x u - 1 ≤ m := by
    by_contra hl
    exact hx (ite_eq_right hl)
  have h1 := hc.dist_triangle (u := u) (v := x) (w := v)
  rw [SimpleGraph.dist_comm (u := u) (v := x)] at h1
  have h2 := hc.dist_triangle (u := x) (v := y) (w := v)
  exact ite_eq_right (by unfold level; omega)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_of_far {u v : V} {k : ℕ} (h : 2*k + 2 ≤ G.dist u v) :
    1 < Fintype.card V := by
  refine Fintype.one_lt_card_iff.mpr ⟨u, v, ?_⟩
  intro huv
  simp [huv] at h

/-- Nilli's lower bound, with the vertex-distance normalization. -/
theorem nilli (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) {u v : V} (huv : 2*k + 2 ≤ G.dist u v) :
    2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / k ≤
      (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, card_of_far G huv⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let r := Real.sqrt ((d : ℝ) - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : r^2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  rw [Nat.cast_succ]
  refine second_two_vectors (G.isHermitian_adjMatrix ℝ) _ _ _
    (radial_ne G u hr1 m) (radial_ne G v hr1 m) ?_ ?_
    (radial_estimate G hc hg hd u hr hr1 m) (radial_estimate G hc hg hd v hr hr1 m)
  · apply sum_eq_zero
    intro x _
    by_cases hx : radial G u r m x = 0
    · exact mul_eq_zero_of_left hx _
    exact mul_eq_zero_of_right _ (separated G hc huv (y := x) (by simp) hx)
  · apply sum_eq_zero
    intro x _
    by_cases hx : radial G u r m x = 0
    · exact mul_eq_zero_of_left hx _
    apply mul_eq_zero_of_right
    rw [G.adjMatrix_mulVec_apply]
    apply sum_eq_zero
    intro y hy
    exact separated G hc huv
      (SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)).le hx

end InterlacingAndEntropy.Spectral
