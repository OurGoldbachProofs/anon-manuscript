import TwistCompatibility.Elliptic.Ports

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Graph.Data
open Matrix hiding row row_sub row_diagonal

variable {K : Type} [Field K] {k n m r : ℕ}

theorem row_add_vectors (a : Fin k → K) (x y : Fin k → V K) :
    row a (x+y) = row a x + row a y := by
  simp [row,smul_add,Finset.sum_add_distrib]

theorem row_add_scalars (a b : Fin k → K) (x : Fin k → V K) :
    row (a+b) x = row a x + row b x := by
  simp [row,add_smul,Finset.sum_add_distrib]

theorem row_scaled (a b : Fin k → K) (x : V K) :
    row a (fun i => b i • x) = (a ⬝ᵥ b) • x := by
  simp [row,dotProduct,Finset.sum_smul,mul_smul]

theorem row_swap (M : Matrix (Fin k) (Fin m) K) (l : Fin k → K) (v : Fin m → V K) :
    row l (fun i => row (M i) v) = row (Mᵀ *ᵥ l) v := by
  simp only [row,mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,transpose_apply,mul_smul]
  rw [Finset.sum_comm]
  simp only [smul_comm (l _) (M _ _)]

variable [CharP K 2] (P : Ports K n) (D : Data K k) (f : Fin k → K)

theorem normalize (h : P.Avoid D.normalizedData f) : P.Avoid D f := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,fun p v ho hs => hz p v ho fun i => ?_⟩
  change D.C i (row ((D.W - diagonal D.s) i) v + D.e i • P.h p + f i • P.c p) =
    (A 0 (D.e i) (z i)).mulVec (D.C i (v i))
  rw [row_sub,row_diagonal,sub_add_eq_add_sub,sub_add_eq_add_sub]
  rw [map_sub,map_smul,show D.C i (row (D.W i) v + D.e i • P.h p + f i • P.c p) = _ from hs i,
    graphShift,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,add_sub_cancel_right]

theorem remove_zero (i : Fin k) (p : Fin n → K) (v : Fin k → V K)
    (he : D.e i = 0) (hs : D.s i = 0) (h : P.site D f p v i 0) :
    row (D.W i) v = f i • P.c p := by
  have h0 : P.input D f p v i = 0 := by
    apply (D.C i).injective
    rw [map_zero,h]
    rw [he,hs]
    ext j
    fin_cases j <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two]
  rw [input,he,zero_smul,add_zero] at h0
  ext j
  exact CharTwo.add_eq_zero.mp (congrFun h0 j)

theorem shift_isotropic (h : P.Isotropic) (b : K) : (P.shift b).Isotropic := by
  intro p q
  have ht := h p q
  simp only [shift,LinearMap.add_apply,LinearMap.smul_apply,pair,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at ht ⊢
  grind

section Pivot

variable (u : Split k m r)

/-- The left solution multiplying the boundary column. -/
def solved := (D.pivot u)⁻¹ *ᵥ (f ∘ left u)

/-- New lower-output coefficients. Symmetry gives the very same
coefficients in each remaining input equation. -/
def residual := (f ∘ right u) + (D.cross u)ᵀ *ᵥ solved D f u

def correction := (f ∘ left u) ⬝ᵥ solved D f u

theorem solve_affine (hd : IsUnit (D.pivot u).det)
    (c : V K) (v : Fin k → V K) (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • c) :
    v ∘ left u = (fun i => row (((D.pivot u)⁻¹ * D.cross u) i) (v ∘ right u)) +
      fun i => solved D f u i • c := by
  have hl : (fun i => row (D.pivot u i) (v ∘ left u)) =
      (fun i => row (D.cross u i) (v ∘ right u)) + fun i => f (left u i) • c := by
    funext i
    have h := hv i
    rw [D.split_left u] at h
    ext j
    have hj := congrFun h j
    simp only [Pi.add_apply] at hj ⊢
    grind
  funext i
  rw [Pi.add_apply,row_mul,show solved D f u i • c = row ((D.pivot u)⁻¹ i)
    (fun j => f (left u j) • c) from (row_scaled _ (f ∘ left u) _).symm,
    ← row_add_vectors, ← hl, ← row_mul,nonsing_inv_mul _ hd,row_one]

theorem output_correction (he : ∀ i, D.e (left u i) = 0)
    (hd : IsUnit (D.pivot u).det) (c : V K) (v : Fin k → V K)
    (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • c) :
    row f v = row (residual D f u) (v ∘ right u) + correction D f u • c := by
  rw [split_row u f,solve_affine D f u hd c v hv,row_add_vectors,row_swap,row_scaled,
    transpose_mul,transpose_nonsing_inv,D.pivot_symm u he,← Matrix.mulVec_mulVec,
    residual,row_add_scalars]
  unfold correction solved
  abel

theorem input_correction (he : ∀ i, D.e (left u i) = 0)
    (hd : IsUnit (D.pivot u).det) (p : Fin n → K) (v : Fin k → V K)
    (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • P.c p) (i : Fin r) :
    (P.shift (correction D f u)).input (D.reduced u he) (residual D f u) p (v ∘ right u) i =
      P.input D f p v (right u i) := by
  change row ((D.remain u - (D.cross u)ᵀ * (D.pivot u)⁻¹ * D.cross u) i) (v ∘ right u) +
    D.e (right u i) • P.h p + (f (right u i) + ((D.cross u)ᵀ *ᵥ solved D f u) i) • P.c p = _
  rw [input,D.split_right u he,solve_affine D f u hd _ _ hv,row_add_vectors,row_scaled,
    Matrix.mul_assoc,row_sub,row_mul,add_smul]
  ext j
  simp only [Pi.add_apply, sub_eq_add_neg, CharTwo.neg_eq]
  change _ + _ + (_ + (((D.cross u)ᵀ i ⬝ᵥ solved D f u) • P.c p) j) = _
  abel

end Pivot
end TwistCompatibility.Elliptic.Ports
