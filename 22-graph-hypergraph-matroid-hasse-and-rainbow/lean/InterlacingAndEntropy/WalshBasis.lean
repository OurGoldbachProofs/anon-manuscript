module
public import InterlacingAndEntropy.BooleanRestriction

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Cube

open Finset Module
open scoped Classical
variable {n d : ℕ}

def vector (s : Finset (Fin n)) (x : Q n) : ℝ := walsh s x

theorem walsh_independent (n : ℕ) :
    LinearIndependent ℝ (vector (n := n)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have e : ∑ x : Q n, (∑ s, a s * vector s x) * vector i x = 0 := by
    apply sum_eq_zero
    intro x _
    have he := congrFun h x
    rw [Finset.sum_apply (M := fun _ : Q n => ℝ) x univ (fun s => a s • vector s)] at he
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [he, zero_mul]
  simp_rw [sum_mul, mul_assoc] at e
  rw [sum_comm] at e
  simp_rw [← mul_sum] at e
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · have hi (x : Q n) : vector i x * vector i x = 1 := by
      rcases walsh_unit i x with he|he <;> simp [vector, he]
    simpa [hi] using e
  · intro j _ hji
    have hz : ∑ x : Q n, vector j x * vector i x = 0 := by
      unfold vector
      exact_mod_cast orthogonal j i hji
    rw [hz, mul_zero]

def walshBasis (n : ℕ) : Basis (Finset (Fin n)) ℝ (Q n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (walsh_independent n)
    (by rw [Fintype.card_finset, finrank_pi, Q.card, Fintype.card_fin])

theorem unsigned_basis (s : Finset (Fin n)) (x : Q n) :
    ∑ i, walshBasis n s (toggle i x) = ((n : ℝ) - 2*s.card) * walshBasis n s x := by
  simp only [walshBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  change ∑ i, (walsh s (toggle i x) : ℝ) = ((n : ℝ) - 2*s.card) * (walsh s x : ℝ)
  exact_mod_cast unsigned_eigen s x

/-- Coefficient of the indicated monomial by Boolean Möbius inversion. -/
def mobius (b : Q n → Bool) (e : Fin d ↪ Fin n) : ℤ :=
  ∑ x : Q d, (∏ i, if x i then (1:ℤ) else -1) * if b (embedFace e x) then 1 else 0

theorem signed_coeff (b : Q n → Bool) (e : Fin d ↪ Fin n) (hd : 0 < d) :
    difference b e = -2 * ((-1:ℤ)^d * mobius b e) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hz : (∑ x : Q d, walsh univ x) = 0 := by
    have h := orthogonal (n := d) univ ∅ univ_nonempty.ne_empty
    simpa [show ∀ x : Q d, walsh ∅ x = 1 by simp [walsh]] using h
  have he (x : Q d) : (-1:ℤ)^d * ∏ i, (if x i then (1:ℤ) else -1) = walsh univ x := by
    have hh : (-1:ℤ)^d = ∏ _ : Fin d, (-1:ℤ) := by simp
    rw [hh, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases x i <;> simp [signBit]
  unfold difference mobius
  conv_lhs => rw [← sub_zero (∑ x : Q d, _), ← hz]
  simp only [mul_sum, ← mul_assoc]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have := he x
  cases h : b (embedFace e x) <;> simp [signBit]
  linarith

theorem sensitivity_by_coefficient (b : Q n → Bool) (e : Fin d ↪ Fin n)
    (h : mobius b e ≠ 0) : Real.sqrt d ≤ sensitivity b := by
  cases d with
  | zero => simp
  | succ m =>
    have hd : difference b e ≠ 0 := by
      rw [signed_coeff b e (Nat.succ_pos m)]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (by norm_num)) h)
    simpa using restriction_bound b e hd

end InterlacingAndEntropy.Cube
