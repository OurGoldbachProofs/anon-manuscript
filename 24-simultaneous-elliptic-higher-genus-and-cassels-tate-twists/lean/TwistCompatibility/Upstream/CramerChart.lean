import TwistCompatibility.Upstream.ChartJacobian
import TwistCompatibility.Upstream.BorderedRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Upstream.Frequency

namespace Chart
open Matrix MvPolynomial
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Field K] [CharP K 2]

/-- Solve on principal rows, then use the rank condition to recover the missing equation. -/
theorem cramerRelation (T : Matrix τ τ K) (e : ι → τ)
    (ht : T.transpose = T) (he : (T.submatrix e e).det ≠ 0)
    (hr : T.rank = Fintype.card ι) (j : τ) :
    let U := T.submatrix e e
    let b := fun i => T (e i) j
    T j j * U.det ^ 2 + ∑ i, T (e i) (e i) * (U.cramer b i) ^ 2 = 0 := by
  classical
  intro U b
  let q := U.cramer b
  let z := (∑ i, q i • Pi.single (e i) (1 : K)) - U.det • Pi.single j 1
  have hz (k : τ) : (T *ᵥ z) k = (∑ i, T k (e i) * q i) - U.det * T k j := by
    simp only [z, mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    simp only [mul_comm]
  have h0 : T *ᵥ z = 0 := by
    apply Pencil.principalKernel T e he hr
    intro i
    rw [hz, sub_eq_zero]
    exact congrFun (U.mulVec_cramer b) i
  have hj := hz j
  rw [h0, Pi.zero_apply, eq_comm, sub_eq_zero] at hj
  have sym (i k : τ) : T i k = T k i := congrArg (fun M => M k i) ht
  have hdot : q ⬝ᵥ b = U.det * T j j := by
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; exact congrArg (· * q i) (sym (e i) j)
  change _ + (∑ i, U i i * q i ^ 2) = _
  rw [← quadratic U (fun i k => sym (e i) (e k)), show U *ᵥ q = U.det • b from U.mulVec_cramer b,
    dotProduct_smul, hdot, smul_eq_mul, ← mul_assoc, ← sq, mul_comm (T j j), CharTwo.add_self_eq_zero]

end Chart
end TwistCompatibility.Upstream.Frequency
