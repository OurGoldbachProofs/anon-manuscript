import FixedResidueHughes.Kloosterman
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FixedResidueHughes
open Finset Polynomial
noncomputable section

section
variable {K : Type} [Field K] [DecidableEq K]

def poleNumerator (s : Finset K) (a : K → K) : K[X] :=
  ∑ i ∈ s, C (a i) * ∏ j ∈ s.erase i, (X-C j)^2

theorem numeratorAtPole (s : Finset K) (a : K → K) (i : K)
    (hi : i ∈ s) (ha : a i ≠ 0) : (poleNumerator s a).eval i ≠ 0 := by
  unfold poleNumerator
  rw [eval_finsetSum, sum_eq_single_of_mem i hi]
  · rw [eval_mul, eval_C, eval_prod]
    apply mul_ne_zero ha
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hj).1))
  intro j hj h
  rw [eval_mul, eval_prod]
  have e : i ∈ s.erase j := mem_erase.mpr ⟨Ne.symm h,hi⟩
  rw [prod_eq_zero e (by simp), mul_zero]

theorem numeratorDegree (s : Finset K) (a : K → K) :
    (poleNumerator s a).natDegree ≤ (s.card-1)*2 := by
  unfold poleNumerator
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply le_trans (natDegree_prod_le _ _)
  simp [card_erase_of_mem hi, natDegree_pow]

theorem stationaryBound (s T : Finset K) (a : K → K) (i : K)
    (hi : i ∈ s) (ha : a i ≠ 0)
    (ht : ∀ x ∈ T, (∑ j ∈ s, a j * ∏ k ∈ s.erase j, (x-k)^2)=0) :
    T.card ≤ (s.card-1)*2 := by
  have hn : poleNumerator s a ≠ 0 := by
    intro he
    exact numeratorAtPole s a i hi ha (by rw [he, eval_zero])
  apply le_trans _ (numeratorDegree s a)
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots hn).mpr
  change (poleNumerator s a).eval x = 0
  simp only [poleNumerator,eval_finsetSum,eval_mul, eval_prod,eval_C,eval_pow,
    eval_sub, eval_X]
  exact ht x hx

omit [DecidableEq K] in
theorem quarticRadical (a : K) (ha : a ≠ 0) (T : Finset K)
    (h : ∀ x ∈ T, a*x^4=x) : T.card ≤ 4 := by
  let p := C a * X^4 - X
  have hd : p.natDegree = 4 := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp [natDegree_C_mul ha]
    · simp [natDegree_C_mul ha]
  have hp : p ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hd
    contradiction
  rw [← hd]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots hp).mpr
  change p.eval x=0
  simp [p,h x hx]

end

theorem cubicShift {K : Type} [CommRing K] [CharP K 2] (x t : K) :
    (x+t)^3-x^3 = x^2*t+x*t^2+t^3 ∧ (x+t)^2=x^2+t^2 := by
  have h : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  constructor
  · linear_combination (x^2*t+x*t^2)*h
  · linear_combination (x*t)*h

theorem inverseJet {K : Type} [CommRing K] (a x t : K) (h : t^3=0) (hx : a*x=1) :
    (x+t)*(a-a^2*t+a^3*t^2) = 1 := by
  linear_combination (1-a*t+a^2*t^2)*hx + a^3*h

theorem jetThreshold (e v : ℕ) (hv : 3*v+2 ≤ e) :
    let s := (e+2)/3
    let j := e-s-2*v-1
    s+j+2*v+1 = e ∧ e ≤ 2*s+v+2*j ∧ e ≤ 3*s := by
  dsimp only
  omega

theorem binaryThird (e : ℕ) :
    (e%3 = 1 → 6*(e-e/3) ≤ 4*e+3) ∧
      (e%3 ≠ 1 → 3*(e-(e+1)/3) ≤ 2*e) := by omega

section
variable {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [CommSemiring R]

def alternatingWalk (A : Matrix I J R) (B : Matrix J I R) :
    ℕ → I → I → R
  | 0, x, y => if x=y then 1 else 0
  | k+1, x, y => ∑ z, (alternatingWalk A B k x z) * (∑ u, A z u * B u y)

theorem walkProduct (A : Matrix I J R) (B : Matrix J I R) (k : ℕ) (x y : I) :
    alternatingWalk A B k x y = ((A*B)^k) x y := by
  induction k generalizing y with
  | zero => simp [alternatingWalk, Matrix.one_apply]
  | succ k ih =>
    rw [alternatingWalk, pow_succ, Matrix.mul_apply]
    exact sum_congr rfl (fun z _ => by rw [ih,Matrix.mul_apply])

theorem cycleTrace (A : Matrix I J R) (B : Matrix J I R) (k : ℕ) :
    (∑ x, alternatingWalk A B k x x) = Matrix.trace ((A*B)^k) := by
  simp [walkProduct, Matrix.trace, Matrix.diag]

theorem fourthCycle (A : Matrix I J R) (B : Matrix J I R) :
    Matrix.trace ((A*B)^2) =
      ∑ x, ∑ z, ∑ w, ∑ y, A x y * B y z * (A z w * B w x) := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sum_mul, mul_sum]

end

theorem oneEigenvalue {ι : Type} [Fintype ι] (w : ι → ℚ)
    (h : ∀ i, 0 ≤ w i) (k : ℕ) (j : ι) :
    w j ^ k ≤ ∑ i, w i ^ k :=
  single_le_sum (f := fun i => w i ^ k) (fun i _ => pow_nonneg (h i) k) (mem_univ j)

end
end FixedResidueHughes

namespace FixedResidueHughes
open Finset

/-- The top digit has an additive phase over the residue field. -/
theorem topOrthogonality {K L : Type} [Field K] [Fintype K] [Field L]
    [DecidableEq K] (ψ : K → L) (h₀ : ψ 0 = 1)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hn : ∃ x, ψ x ≠ 1) (a : K) :
    ∑ x : K, ψ (a*x) = if a=0 then (Fintype.card K : L) else 0 := by
  by_cases ha : a = 0
  · simp [ha,h₀]
  rw [ite_eq_right ha]
  obtain ⟨u,hu⟩ := hn
  have shift : (∑ x : K, ψ (a*x)) * ψ u = ∑ x : K, ψ (a*x) := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (u/a)) _ _ (fun x => ?_)
    change ψ (a*x) * ψ u = ψ (a*(x+u/a))
    rw [← hψ, mul_add, mul_div_cancel₀ _ ha]
  by_contra h
  exact hu ((mul_eq_left₀ h).mp shift)

theorem topDigitSupport {K L : Type} [Field K] [DecidableEq K] [Fintype K]
    [Field L] (ψ : K → L) (h₀ : ψ 0 = 1)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hn : ∃ x, ψ x ≠ 1)
    (S : Finset K) (a : K → K) (v : K → L) :
    ∑ x ∈ S, ∑ t : K, v x * ψ (a x*t) =
      (Fintype.card K : L) * ∑ x ∈ S.filter (fun x => a x = 0), v x := by
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, topOrthogonality ψ h₀ hψ hn]
  by_cases h : a x = 0 <;> simp [h,mul_comm]

end FixedResidueHughes
