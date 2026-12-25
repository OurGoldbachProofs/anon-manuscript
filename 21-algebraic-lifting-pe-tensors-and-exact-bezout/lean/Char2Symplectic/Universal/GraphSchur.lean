import Char2Symplectic.Universal.GraphAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- Enlarge the selected principal block by the remaining indices in f. -/
def bordered (D : Matrix m m K) (B : Matrix m n K) (W : Matrix n n K)
    {r : ℕ} (f : Fin r → n) : Matrix (m ⊕ Fin r) (m ⊕ Fin r) K :=
  Matrix.fromBlocks D (B.submatrix id f) (B.transpose.submatrix f id) (W.submatrix f f)

theorem bordered_det (D : Matrix m m K) [Invertible D] (B : Matrix m n K) (W : Matrix n n K)
    {r : ℕ} (f : Fin r → n) :
    (bordered D B W f).det = D.det * ((W - B.transpose * D⁻¹ * B).submatrix f f).det := by
  rw [bordered, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rfl

variable [CharP K 2]

/-- A maximal nonsingular principal block leaves zero on the residual symmetric
indices. It suffices to exclude extensions by one and two indices. -/
theorem schurZero (D : Matrix m m K) [Invertible D] (B : Matrix m n K) (W : Matrix n n K)
    (T : Set n) (hD : D.transpose = D) (hW : ∀ i ∈ T, ∀ j ∈ T, W i j = W j i)
    (hmax : ∀ r : ℕ, r = 1 ∨ r = 2 → ∀ f : Fin r → n, (∀ a, f a ∈ T) →
      (bordered D B W f).det = 0) :
    ∀ i ∈ T, ∀ j ∈ T, (W - B.transpose * D⁻¹ * B) i j = 0 := by
  let S := W - B.transpose * D⁻¹ * B
  have hdet (r : ℕ) (hr : r = 1 ∨ r = 2) (f : Fin r → n) (hf : ∀ a, f a ∈ T) :
      (S.submatrix f f).det = 0 := by
    have hm := hmax r hr f hf
    rw [bordered_det] at hm
    exact (mul_eq_zero.mp hm).resolve_left (Matrix.isUnit_det_of_invertible D).ne_zero
  have hd (i : n) (hi : i ∈ T) : S i i = 0 := by
    have hh := hdet 1 (.inl rfl) (fun _ => i) (fun _ => hi)
    rw [Matrix.det_fin_one] at hh
    exact hh
  intro i hi j hj
  have hs : S i j = S j i := by
    have h := congrArg (fun A : Matrix n n K => A i j) (schurReciprocity W B D hD)
    change S i j + S j i = W i j + W j i at h
    rw [hW i hi j hj, CharTwo.add_self_eq_zero] at h
    exact CharTwo.add_eq_zero.mp h
  have hp := hdet 2 (.inr rfl) ![i, j] (by intro a; fin_cases a; exact hi; exact hj)
  rw [Matrix.det_fin_two] at hp
  change S i i * S j j - S i j * S j i = 0 at hp
  rw [hd i hi, hd j hj, zero_mul, zero_sub, neg_eq_zero, ← hs] at hp
  exact (mul_eq_zero.mp hp).elim id id

#print axioms bordered_det
#print axioms schurZero

end Char2Symplectic.Universal.Graph
