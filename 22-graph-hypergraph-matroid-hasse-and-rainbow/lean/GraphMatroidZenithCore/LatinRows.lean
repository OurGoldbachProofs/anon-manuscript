import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic

/-! Extract the two sets of exponents in a product of powers of row forms. -/

noncomputable section
namespace GraphMatroidZenith

open MvPolynomial Finset

variable {ι R : Type*} [CommRing R]

abbrev LatinVars (ι R : Type*) [CommRing R] := MvPolynomial (ι × ι) R

abbrev LatinDouble (ι R : Type*) [CommRing R] := MvPolynomial ι (LatinVars ι R)

/-- Differentiate in the inner alphabet, leaving the outer alphabet fixed. -/
def LatinDiff (e : ι × ι) (P Q : LatinDouble ι R) : Prop :=
  ∀ d, pderiv e (P.coeff d) = Q.coeff d

variable [DecidableEq ι] {e : ι × ι} {P Q U V : LatinDouble ι R}

omit [DecidableEq ι] in
theorem latinDiff_sum {τ : Type*} {s : Finset τ} {f g : τ → LatinDouble ι R}
    (h : ∀ i ∈ s, LatinDiff e (f i) (g i)) :
    LatinDiff e (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d
  rw [coeff_sum, coeff_sum, map_sum]
  exact sum_congr rfl (fun i hi => h i hi d)

theorem latinDiff_mul (h : LatinDiff e P Q) (h' : LatinDiff e U V) :
    LatinDiff e (P * U) (Q * U + P * V) := by
  intro d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [pderiv_mul, h _, h' _])

theorem latinDiff_one (e : ι × ι) : LatinDiff e (1 : LatinDouble ι R) 0 := by
  intro d
  simp [coeff_one, apply_ite (pderiv e)]

theorem latinDiff_pow (h : LatinDiff e P Q) (k : ℕ) :
    LatinDiff e (P ^ k) (k * P ^ (k - 1) * Q) := by
  induction k with
  | zero => simpa using latinDiff_one (R := R) e
  | succ k ih =>
    rw [pow_succ]
    convert latinDiff_mul ih h using 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

theorem latinDiff_prod_zero {f : ι → LatinDouble ι R} {s : Finset ι}
    (h : ∀ i ∈ s, LatinDiff e (f i) 0) : LatinDiff e (∏ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using latinDiff_one (R := R) e
  | @insert a s ha ih =>
    rw [prod_insert ha]
    simpa using latinDiff_mul (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

variable [Fintype ι]

def latinForm (R : Type*) [CommRing R] (i : ι) : LatinDouble ι R :=
  ∑ j : ι, C (X (i,j)) * X j

theorem latinDiff_form (a b i : ι) :
    LatinDiff (a,b) (latinForm R i) (if i = a then X b else 0) := by
  have h : LatinDiff (a,b) (latinForm R i)
      (∑ j : ι, if (i,j) = (a,b) then X j else 0) := by
    apply latinDiff_sum
    intro j _ d
    rw [coeff_C_mul, pderiv_mul]
    by_cases h : (i,j) = (a,b) <;>
      simp [h, coeff_X, apply_ite (pderiv (a,b))]
  simpa [ite_and] using h

theorem latinDiff_powers (a b : ι) (r : ι → ℕ) :
    LatinDiff (a,b) (∏ i, latinForm R i ^ (r i + if i = a then 1 else 0))
      ((↑(r a + 1 : ℕ) : LatinDouble ι R) * (∏ i, latinForm R i ^ r i) * X b) := by
  have h : LatinDiff (a,b) (∏ i ∈ univ.erase a, latinForm R i ^ r i) 0 := by
    apply latinDiff_prod_zero
    intro i hi
    simpa [(mem_erase.mp hi).1] using
      (latinDiff_pow (latinDiff_form (R := R) a b i) (r i))
  have h' := latinDiff_mul (latinDiff_pow (latinDiff_form (R := R) a b a) (r a + 1)) h
  have hprod : (∏ i ∈ univ.erase a, latinForm R i ^ (r i + if i = a then 1 else 0)) =
      ∏ i ∈ univ.erase a, latinForm R i ^ r i := by
    apply prod_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]
  rw [← mul_prod_erase _ _ (mem_univ a), hprod,
    ← mul_prod_erase _ (fun i => latinForm R i ^ r i) (mem_univ a)]
  simp only [↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero] at h' ⊢
  convert h' using 1
  ring

def latinDeg (d : ι × ι →₀ ℕ) (i : ι) : ℕ := ∑ j, d (i,j)

def latinMargin (d : ι × ι →₀ ℕ) : ι →₀ ℕ :=
  ∑ j, Finsupp.single j (∑ i, d (i,j))

theorem latinDeg_succ (d : ι × ι →₀ ℕ) (a b i : ι) :
    latinDeg (d + Finsupp.single (a,b) 1) i =
      latinDeg d i + if i = a then 1 else 0 := by
  simp [latinDeg, Finsupp.single_apply, ite_and, sum_add_distrib, eq_comm]

theorem latinMargin_succ (d : ι × ι →₀ ℕ) (a b : ι) :
    latinMargin (d + Finsupp.single (a,b) 1) = latinMargin d + Finsupp.single b 1 := by
  unfold latinMargin
  simp only [Finsupp.add_apply, Finsupp.single_apply, sum_add_distrib, Finsupp.single_add]
  congr 1
  simp [ite_and, apply_ite (Finsupp.single _)]

theorem latinFactorial_succ (r : ι → ℕ) (a : ι) :
    (∏ i, ((r i + if i = a then 1 else 0).factorial : R)) =
      ↑(r a + 1 : ℕ) * ∏ i, ((r i).factorial : R) := by
  rw [← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase _ (fun i => ((r i).factorial : R)) (mem_univ a), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · apply prod_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]

/-- One distinct differentiation per selected edge removes the corresponding
column variable and contributes the falling factorial of its row. -/
theorem latinRows (d : ι × ι →₀ ℕ) (hd : ∀ e, d e ≤ 1) :
    ((∏ i, latinForm R i ^ latinDeg d i).coeff (latinMargin d)).coeff d =
      ∏ i, ((latinDeg d i).factorial : R) := by
  induction d using Finsupp.induction₂ with
  | zero => simp [latinDeg, latinMargin]
  | add_single e n d he hn ih =>
    rcases e with ⟨a,b⟩
    rw [Finsupp.notMem_support_iff] at he
    have h1 := hd (a,b)
    simp only [Finsupp.add_apply, he, Finsupp.single_eq_same, zero_add] at h1
    obtain rfl : n = 1 := by omega
    have h2 : ∀ e, d e ≤ 1 := fun e => (Nat.le_add_right _ _).trans (hd e)
    specialize ih h2
    have h := latinDiff_powers (R := R) a b (latinDeg d)
      (latinMargin d + Finsupp.single b 1)
    rw [coeff_mul_X, ← C_eq_natCast, coeff_C_mul] at h
    have hg := congrArg (fun Q : LatinVars ι R => Q.coeff d) h
    simp only [coeff_pderiv, he, Nat.cast_zero, zero_add, mul_one, ← C_eq_natCast,
      coeff_C_mul, ih] at hg
    simp_rw [latinDeg_succ, latinMargin_succ, latinFactorial_succ]
    exact hg

theorem latinRegularRows (d : ι × ι →₀ ℕ) (r : ℕ)
    (hd : ∀ e, d e ≤ 1) (hr : ∀ i, ∑ j, d (i,j) = r) (hc : ∀ j, ∑ i, d (i,j) = r) :
    ((∏ i, latinForm R i ^ r).coeff (∑ j : ι, Finsupp.single j r)).coeff d =
      (r.factorial : R) ^ Fintype.card ι := by
  simpa [latinDeg, latinMargin, hr, hc] using latinRows (R := R) d hd

end GraphMatroidZenith
