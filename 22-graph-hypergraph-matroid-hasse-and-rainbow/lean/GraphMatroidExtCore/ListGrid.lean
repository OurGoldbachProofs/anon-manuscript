import GraphMatroidExtCore.HeteroGrid
import GraphMatroidExtCore.HasseTaylor

namespace GraphMatroidExt
open MvPolynomial Finset
variable {K I T : Type*} [Field K]

noncomputable def axis (i : I) (u : Polynomial K) : MvPolynomial I K :=
  ∑ j ∈ range (u.natDegree+1), C (u.coeff j) * X i ^ j

theorem axisValue (i : I) (u : Polynomial K) (x : I → K) :
    eval x (axis i u) = u.eval (x i) := by
  simp only [axis, map_sum,map_mul,eval_C,map_pow,eval_X,Polynomial.eval_eq_sum_range]

theorem axisBound [DecidableEq I] (i j : I) (u : Polynomial K) :
    degreeOf i (axis j u) ≤ if i = j then u.natDegree else 0 := by
  unfold axis
  apply le_trans (degreeOf_sum_le _ _ _)
  apply Finset.sup_le
  intro k hk
  apply le_trans (degreeOf_mul_le _ _ _)
  rw [degreeOf_C,zero_add]
  apply le_trans (degreeOf_pow_le _ _ _)
  rw [degreeOf_X]
  by_cases h : i = j
  · simpa [h] using Nat.le_of_lt_succ (mem_range.mp hk)
  · simp [h]

theorem listHeterogeneous [Fintype I] [Fintype T] (p : ℕ) [ExpChar K p]
    (L : I → Finset K) (u : I → Polynomial K) (k : I → ℕ)
    (hm : ∀ i, 1 < p ^ k i) (hr : ∀ i, 0 < (u i).natDegree)
    (size : ∀ i, p ^ k i * (u i).natDegree = (L i).card)
    (lift : ∀ i, ∀ x ∈ L i, (u i).eval (x ^ p ^ k i) = x)
    (c : T → K) (d : T → I → ℕ) (hd : ∀ t i, d t i + 1 < (L i).card + p ^ k i) :
    (∃ x, (∀ i, x i ∈ L i) ∧ sumTerms c d x ≠ 0) ↔
    ∃ a, (jetForm (fun i => p ^ k i) (fun i => axis i (u i)) c d).coeff a ≠ 0 := by
  classical
  apply gridTest
  · intro x hx i
    rw [axisValue]
    exact lift i _ (hx i)
  · intro i
    exact iterateFrobenius_inj K p (k i)
  apply jetBudget _ (fun i => (u i).natDegree)
  · intro i
    simpa using axisBound i i (u i)
  · intro i j h
    exact Nat.eq_zero_of_le_zero (by simpa [h] using axisBound i j (u j))
  · intro i
    rw [← size]
    exact Nat.mul_pos (lt_trans Nat.zero_lt_one (hm i)) (hr i)
  · intro t i
    rw [← size]
    exact sharpBudget (hm i) (hr i) (by rw [size]; exact hd t i)

section Excess
open Polynomial
theorem listExcess (m : ℕ) (hm : 1 < m) (L : Finset K) (u : Polynomial K)
    (hr : 0 < u.natDegree) (size : m * u.natDegree = L.card)
    (lift : ∀ x ∈ L, u.eval (x ^ m) = x) :
    let P := Polynomial.X ^ (m-1) * (u.comp (Polynomial.X ^ m) - Polynomial.X)
    let Q := u ^ m - Polynomial.X
    P.natDegree = L.card + (m-1) ∧ (∀ x ∈ L, P.eval x = 0) ∧
      Q.natDegree = L.card ∧ Q ≠ 0 ∧ (∀ x ∈ L, Q.eval (x ^ m) = 0) := by
  have large : 1 < L.card := by rw [← size]; nlinarith
  have left : (u.comp (Polynomial.X ^ m)).natDegree = L.card := by
    rw [natDegree_comp,natDegree_X_pow,mul_comm,size]
  have right : (u^m).natDegree = L.card := by rw [natDegree_pow,size]
  have dl : (u.comp (Polynomial.X ^ m) - Polynomial.X).natDegree = L.card := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [left,natDegree_X]; exact large),left]
  have dr : (u^m - Polynomial.X).natDegree = L.card := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [right,natDegree_X]; exact large),right]
  have ne (q : Polynomial K) (e : q.natDegree = L.card) : q ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at e
    omega
  refine ⟨?_,?_,dr,ne _ dr,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (ne _ dl),
      natDegree_X_pow,dl,add_comm]
  · intro x hx
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,eval_comp,Polynomial.eval_pow,
      Polynomial.eval_X,lift _ hx,sub_self,mul_zero]
  · intro x hx
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,lift _ hx,sub_self]
end Excess
end GraphMatroidExt
