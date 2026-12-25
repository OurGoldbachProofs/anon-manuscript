import GraphMatroidCore.ParityCovering
import Mathlib.FieldTheory.Finite.Basic

namespace GraphMatroid
open Polynomial Matrix

variable {K : Type*} [Field K] [Fintype K]

noncomputable def vanish (K : Type*) [Field K] [Fintype K] : K[X] :=
  X ^ Fintype.card K - X

noncomputable def jet (P : K[X]) := P + vanish K * derivative P

theorem vanishDegree : (vanish K).natDegree = Fintype.card K := by
  unfold vanish
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_X]
  exact Fintype.one_lt_card

theorem vanishNe : vanish K ≠ 0 := by
  intro h
  have h' := vanishDegree (K := K)
  rw [h, natDegree_zero] at h'
  exact Fintype.card_ne_zero h'.symm

theorem vanishes (x : K) : (vanish K).eval x = 0 := by
  simp [vanish, FiniteField.pow_card]

theorem jetEval (P : K[X]) (x : K) : (jet P).eval x = P.eval x := by
  simp [jet, vanishes]

theorem jetProduct (P : K[X]) : jet (vanish K * P) = vanish K ^ 2 * derivative P := by
  have h : derivative (vanish K) = -1 := by
    simp [vanish, derivative_X_pow]
  rw [jet, derivative_mul, h]
  ring

theorem jetSharp : jet (vanish K * X) ≠ 0 ∧
    (vanish K * X).natDegree = Fintype.card K + 1 ∧
    ∀ x : K, (jet (vanish K * X)).eval x = 0 := by
  refine ⟨?_, ?_, fun x => by rw [jetEval, eval_mul, vanishes, zero_mul]⟩
  · rw [jetProduct, derivative_X, mul_one]
    exact pow_ne_zero 2 vanishNe
  · rw [natDegree_mul vanishNe X_ne_zero, vanishDegree, natDegree_X]

theorem jetTest (P : K[X]) (hd : P.natDegree ≤ Fintype.card K) :
    jet P ≠ 0 ↔ ∃ x : K, P.eval x ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    have er : P % vanish K = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      · intro x
        have hq := congrArg (eval x) (EuclideanDomain.mod_add_div P (vanish K))
        rw [eval_add, eval_mul, vanishes, zero_mul, add_zero, hz] at hq
        exact hq
      · have hm := natDegree_mod_lt P (show (vanish K).natDegree ≠ 0 by
          rw [vanishDegree]; exact Fintype.card_ne_zero)
        rwa [vanishDegree] at hm
    let Q := P / vanish K
    have e : P = vanish K * Q := by
      simpa only [er, zero_add] using (EuclideanDomain.mod_add_div P (vanish K)).symm
    apply h
    rw [e, jetProduct]
    by_cases hQ : Q = 0
    · rw [hQ, derivative_zero, mul_zero]
    rw [e, natDegree_mul vanishNe hQ, vanishDegree] at hd
    rw [derivative_of_natDegree_zero (by omega : Q.natDegree = 0), mul_zero]
  · rintro ⟨x, hx⟩ h
    exact hx (by rw [← jetEval, h, eval_zero])

theorem parityTest [CharP K 2] {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I K[X]) (hs : M.IsSymm) (d : I → K[X])
    (hd : ∀ i, derivative (M i i) = d i * d i)
    (bound : M.det.natDegree ≤ Fintype.card K) :
    coverWeight (spike M (fun i => vanish K * d i) d Finset.univ) ≠ 0 ↔
    ∃ x : K, coverWeight (M.map (eval x)) ≠ 0 := by
  rw [coverLift M hs d hd, ← jet, jetTest _ bound]
  apply exists_congr
  intro x
  have hs' : (M.map (eval x)).IsSymm := by
    ext i j
    simp [hs.apply j i]
  rw [← detCover _ hs']
  exact Iff.of_eq (congrArg (· ≠ 0) ((evalRingHom x).map_det M))

end GraphMatroid
