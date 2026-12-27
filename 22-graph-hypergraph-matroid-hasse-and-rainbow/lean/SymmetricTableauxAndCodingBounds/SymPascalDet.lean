module

public import SymmetricTableauxAndCodingBounds.SymPascalRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Lattice

open Finset

open Polynomial

noncomputable section

variable {n k : ℕ}

/-- All columns use the same degree n. The variable is the negative row parameter. -/
def pascalColumn (n j : ℕ) : ℚ[X] :=
  C (n.factorial : ℚ)⁻¹ * (descPochhammer ℚ n).comp (C (j : ℚ) - X)

lemma pascalColumn_degree (n j : ℕ) : (pascalColumn n j).natDegree ≤ n := by
  unfold pascalColumn
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, descPochhammer_natDegree]
  exact mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_sub_le ..).trans (by simp))

lemma pascalColumn_eval (n j a : ℕ) :
    (pascalColumn n j).eval (-(a : ℚ)) = ((a+j).choose n : ℚ) := by
  unfold pascalColumn
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X,
    show (j : ℚ) - -a = ((a+j : ℕ) : ℚ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero)]

def pascalMatrix (v : Fin (n+1) → ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => ((v i + j.val).choose n : ℚ)

def pascalCoeffs (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => (pascalColumn n j.val).coeff i.val

lemma pascal_factor (v : Fin (n+1) → ℕ) :
    pascalMatrix v = Matrix.vandermonde (fun i => -(v i : ℚ)) * pascalCoeffs n := by
  ext i j
  rw [pascalMatrix, Matrix.of_apply, ← pascalColumn_eval, eval_eq_sum,
    Polynomial.sum_eq_of_subset (fun e a => a * (-(v i : ℚ)) ^ e) (fun _ => zero_mul _)
      (supp_subset_range (Nat.lt_succ_of_le (pascalColumn_degree n j.val))),
    ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.vandermonde_apply, pascalCoeffs, Matrix.of_apply, mul_comm]

lemma pascal_reference (n : ℕ) :
    (pascalMatrix (fun i : Fin (n+1) => n - i.val)).det = 1 := by
  have h : (pascalMatrix (fun i : Fin (n+1) => n - i.val)).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [pascalMatrix, Matrix.of_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular h]
  exact prod_eq_one fun i _ => by
    rw [pascalMatrix, Matrix.of_apply, Nat.sub_add_cancel (by omega), Nat.choose_self,
      Nat.cast_one]

lemma factorial_product (n : ℕ) :
    (∏ i : Fin (n+1), (i.val.factorial : ℚ)) = (n.superFactorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Nat.superFactorial_succ, Nat.cast_mul]
    simp only [Fin.val_castSucc, Fin.val_last, ih, mul_comm]

lemma pascal_normalization (n : ℕ) :
    (pascalCoeffs n).det * (∏ i : Fin (n+1), (i.val.factorial : ℚ)) = 1 := by
  have ref := pascal_reference n
  have h (i : Fin (n+1)) : -((n - i.val : ℕ) : ℚ) = (i.val : ℚ) - n := by
    rw [Nat.cast_sub (by omega)]
    ring
  rw [pascal_factor, Matrix.det_mul, funext h,
    Matrix.det_vandermonde_sub (fun i : Fin (n+1) => (i.val : ℚ)) n,
    Matrix.det_vandermonde_id_eq_superFactorial] at ref
  rw [factorial_product, mul_comm, ref]

theorem pascal_determinant (v : Fin (n+1) → ℕ) :
    (pascalMatrix v).det * (∏ j : Fin (n+1), (j.val.factorial : ℚ)) =
      ∏ i, ∏ j ∈ univ.filter (i < ·), ((v i : ℚ) - v j) := by
  rw [pascal_factor, Matrix.det_mul, mul_assoc, pascal_normalization, mul_one,
    Matrix.det_vandermonde]
  refine prod_congr rfl fun i _ => ?_
  rw [filter_lt_eq_Ioi]
  exact prod_congr rfl fun j _ => by ring

/-- Principal specialization of Jacobi–Trudi, including the empty shape. -/
theorem schur_one_product {lam : Fin k → ℕ} (hl : Antitone lam) :
    schur lam (fun _ : Fin k => (1 : ℚ)) * (∏ j : Fin k, (j.val.factorial : ℚ)) =
      ∏ i, ∏ j ∈ univ.filter (i < ·), ((target lam i : ℚ) - target lam j) := by
  cases k with
  | zero => simp [empty_schur]
  | succ n =>
    rw [jacobi_trudi _ hl]
    simp_rw [complete_pascal]
    exact pascal_determinant _

end

end SymmetricTableauxAndCodingBounds.Lattice
