import HassePolynomialMethod.TensorExchange
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {R T I : Type*} [CommRing R] [Fintype T] [Fintype I]

def falling (R : Type*) [CommRing R] (d : ℕ) : R[X] :=
  ∏ j ∈ range d, (X - C (j : R))

theorem falling_value (n d : ℕ) :
    (falling R d).eval (n : R) = (d.factorial : R) * (n.choose d : R) := by
  rw [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  induction d with
  | zero => simp [falling]
  | succ d ih =>
    rw [falling,prod_range_succ,eval_mul,← falling,ih,eval_sub,eval_C,eval_X,
      Nat.descFactorial_succ,Nat.cast_mul,mul_comm]
    by_cases h : d ≤ n
    · rw [Nat.cast_sub h]
    · simp [Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem falling_monic (d : ℕ) : (falling R d).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem falling_degree [Nontrivial R] (d : ℕ) : (falling R d).natDegree = d := by
  rw [falling,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]

theorem pascal_line (u : T → R) (d : T → ℕ) :
    (∀ n : ℕ, ∑ t, u t * (falling R (d t)).eval (n : R) = 0) ↔
      ∀ j, ∑ t, u t * (if j = d t then ((d t).factorial : R) else 0) = 0 := by
  let B (j : ℕ) := ∑ t, u t * (if j = d t then ((d t).factorial : R) else 0)
  have e (n : ℕ) : ∑ t, u t * (falling R (d t)).eval (n : R) =
      ∑ j ∈ range (n+1), B j * (n.choose j : R) := by
    simp only [B,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [falling_value]
    by_cases h : d t ≤ n
    · rw [sum_eq_single_of_mem (d t) (mem_range.mpr (by omega))]
      · simp [mul_assoc]
      · intro j _ hj
        simp [hj]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,mul_zero,mul_zero]
      symm
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      simp [show j ≠ d t by omega]
  simp_rw [e]
  change _ ↔ ∀ j, B j = 0
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hx := h j
      rw [sum_range_succ,sum_eq_zero (fun i hi => by rw [ih i (mem_range.mp hi),zero_mul])] at hx
      simpa using hx
  · intro h n
    simp [h]

theorem full_line {N : ℕ} [NeZero N] (u : T → ZMod N) (d : T → ℕ) :
    (∀ x, ∑ t, u t * (falling (ZMod N) (d t)).eval x = 0) ↔
      ∀ j, ∑ t, u t * (if j = d t then ((d t).factorial : ZMod N) else 0) = 0 := by
  rw [← pascal_line]
  exact ⟨fun h n => h n, fun h x => by simpa using h x.val⟩

/-- A single product of factorials, even at non-squarefree moduli. -/
theorem full_box {N : ℕ} [NeZero N] [DecidableEq I]
    (c : T → ZMod N) (d : T → I → ℕ) :
    (∀ x : I → ZMod N, (∑ t, c t * ∏ i, (falling (ZMod N) (d t i)).eval (x i)) = 0) ↔
      ∀ j : I → ℕ, ((∑ t with d t = j, c t) * ∏ i, ((j i).factorial : ZMod N)) = 0 := by
  let L (i : I) (t : T) (x : ZMod N) := (falling (ZMod N) (d t i)).eval x
  let U (i : I) (t : T) (j : ℕ) := if j = d t i then ((d t i).factorial : ZMod N) else 0
  change (∀ x, tensor c L x = 0) ↔ _
  rw [tensor_iff L U (fun i u => full_line u (fun t => d t i)) c]
  apply forall_congr'
  intro j
  rw [tensor,sum_mul,sum_filter]
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases he : d t = j
  · simp [U,he]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt funext he)
    rw [prod_eq_zero (mem_univ i) (by simp [U,Ne.symm hi])]
    simp [he]

theorem factorial_obstruction {N : ℕ} [NeZero N] (a d : ℕ) :
    (∀ x : ZMod N, (a : ZMod N) * (falling (ZMod N) d).eval x = 0) ↔ N ∣ a*d.factorial := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul]
  constructor
  · intro h
    simpa [falling_value] using h (d : ZMod N)
  · intro h x
    rw [← ZMod.natCast_zmod_val x,falling_value,← mul_assoc,h,zero_mul]
end HassePolynomialMethod
