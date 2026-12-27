module

public import InterlacingAndEntropy.SpectralHalf
public import InterlacingAndEntropy.HuangOperator

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp


open InterlacingAndEntropy.Cube

/-- Order the true first-bit slice before the false slice. -/
def splitBit (n : ℕ) : Q (n+1) ≃ Q n ⊕ Q n where
  toFun x := if x 0 then Sum.inl (π x) else Sum.inr (π x)
  invFun := Sum.elim (Fin.cons (α := fun _ => Bool) true) (Fin.cons (α := fun _ => Bool) false)
  left_inv x := by
    have h := Fin.cons_self_tail x
    cases hx : x 0 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr,
      Sum.elim_inl] <;> rw [hx] at h <;> exact h
  right_inv := by
    rintro (x|x) <;> simp [π, Function.comp_def]

/-- The matrix in the cube basis of the recursive signed operator. -/
def huang (n : ℕ) : Matrix (Q n) (Q n) ℝ := Matrix.of fun x y => ε x (f n (e y))

theorem huang_zero : huang 0 = 0 := by
  ext x y
  simp [huang]

theorem huang_step (n : ℕ) :
    huang (n+1) =
      (fromBlocks (huang n) 1 1 (-huang n)).submatrix (splitBit n) (splitBit n) := by
  ext x y
  rw [huang, of_apply, f_succ_apply]
  simp only [huang, ε, e, submatrix_apply, splitBit,
    Equiv.coe_fn_mk]
  cases hx : x 0 <;> cases hy : y 0 <;> simp [duality, Matrix.one_apply]

theorem huang_symmetric (n : ℕ) : (huang n).IsHermitian := by
  induction n with
  | zero => rw [huang_zero]; exact isHermitian_zero
  | succ n ih =>
    rw [huang_step]
    exact (ih.fromBlocks (by simp) ih.neg).submatrix _

theorem huang_square (n : ℕ) : huang n ^ 2 = (n : ℝ) • (1 : Matrix (Q n) (Q n) ℝ) := by
  induction n with
  | zero => simp [huang_zero]
  | succ n ih =>
    have hb : (fromBlocks (huang n) 1 1 (-huang n)) ^ 2 =
        ((n : ℝ)+1) • (1 : Matrix (Q n ⊕ Q n) (Q n ⊕ Q n) ℝ) := by
      rw [sq, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
      rw [sq] at ih
      simp [ih, add_smul, add_comm]
    rw [huang_step, sq, submatrix_mul_equiv, ← sq, hb, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one _ (splitBit n).injective, Nat.cast_succ]

def cubeGraph (n : ℕ) : SimpleGraph (Q n) where
  Adj x y := y ∈ x.adjacent
  symm := ⟨fun _ _ h => Q.adjacent.symm.mp h⟩
  loopless := ⟨fun x h => by obtain ⟨i, hi, _⟩ := h; exact hi rfl⟩

instance cubeDec (n : ℕ) : DecidableRel (cubeGraph n).Adj := fun _ _ => Classical.propDecidable _

theorem huang_weight (n : ℕ) (x y : Q n) :
    |huang n x y| = if (cubeGraph n).Adj x y then 1 else 0 := f_matrix y x

theorem huang_trace (n : ℕ) : (huang n).trace = 0 := by
  apply sum_eq_zero
  intro i _
  apply abs_eq_zero.mp
  rw [diag_apply, huang_weight]
  simp

theorem huang_spectrum (n : ℕ) (hn : 0 < n) :
    let l := (huang_symmetric n).eigenvalues₀
    (∀ i, l i = Real.sqrt n ∨ l i = -Real.sqrt n) ∧
      #{i | l i = Real.sqrt n} = 2^(n-1) ∧ #{i | l i = -Real.sqrt n} = 2^(n-1) := by
  intro l
  have hp : 0 < (n : ℝ) := by positivity
  refine ⟨scalar_square (huang_symmetric n) hp.le (huang_square n), ?_⟩
  obtain ⟨h1, h2⟩ := balanced (huang_symmetric n) hp (huang_square n) (huang_trace n)
  have he : Fintype.card (Q n) = 2 * 2^(n-1) := by
    rw [Q.card, mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h1.trans he),
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans he)⟩

/-- Huang's graph theorem via principal-submatrix interlacing. -/
theorem huang_interlacing (n : ℕ) (hn : 0 < n) (s : Finset (Q n)) (h : 2^(n-1) < #s) :
    Real.sqrt n ≤ ((cubeGraph n).induce (s : Set (Q n))).maxDegree := by
  apply half_degree (cubeGraph n) (huang_symmetric n) (fun i j => (huang_weight n i j).le)
    (by positivity) (huang_square n) (huang_trace n)
  have he : Fintype.card (Q n) = 2 * 2^(n-1) := by
    rw [Q.card, mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  omega

end InterlacingAndEntropy.Spectral
