module

public import SymmetricTableauxAndCodingBounds.CodKrawtchouk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

open Polynomial

noncomputable section

def choosePolynomial (k : ℕ) : ℚ[X] :=
  C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k

lemma choosePolynomial_eval (x k : ℕ) :
    (choosePolynomial k).eval (x : ℚ) = (x.choose k : ℚ) := by
  rw [choosePolynomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast k.factorial_ne_zero)]

lemma choosePolynomial_degree (k : ℕ) : (choosePolynomial k).natDegree ≤ k := by
  unfold choosePolynomial
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ k).le

/-- The rational polynomial in the distance variable. -/
def krawPolynomial (n q k : ℕ) : ℚ[X] :=
  ∑ j ∈ range (k+1), choosePolynomial j * C ((-1 : ℚ)^j) *
    ((choosePolynomial (k-j)).comp (C (n : ℚ) - X) * C (((q : ℚ) - 1)^(k-j)))

theorem krawPolynomial_degree (n q k : ℕ) : (krawPolynomial n q k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans ?_
  have h : (C (n : ℚ) - X).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have h' : (j + (k - j)) ≤ k := by have := mem_range.mp hj; omega
  refine le_trans (add_le_add ((natDegree_mul_C_le _ _).trans (choosePolynomial_degree j))
    ((natDegree_mul_C_le _ _).trans ?_)) h'
  rw [natDegree_comp]
  exact (mul_le_of_le_one_right (Nat.zero_le _) h).trans (choosePolynomial_degree _)

theorem krawPolynomial_eval (n q k x : ℕ) (hx : x ≤ n) :
    (krawPolynomial n q k).eval (x : ℚ) = (Kraw n q k x : ℚ) := by
  rw [krawPolynomial, eval_finsetSum, kraw_choose, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_mul, eval_mul, eval_comp, eval_sub, eval_C, eval_C, eval_X,
    ← Nat.cast_sub hx, choosePolynomial_eval, choosePolynomial_eval, eval_C]
  push_cast
  rfl

end

end SymmetricTableauxAndCodingBounds.Coding
