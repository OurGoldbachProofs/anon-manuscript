import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

noncomputable def stepG (e : MonoidAlgebra K G) (t : ℝ) :=
  1 - (t : K) • (mirror e * mirror e)

theorem stepAdj (e : MonoidAlgebra K G) (t : ℝ) :
    adjG (stepG e t) = stepG e t := by
  rw [stepG, adjSub, adjOne, adjScale, RCLike.star_def, RCLike.conj_ofReal,
    adjMul, adjMirror]

theorem mirrorSquare (e : MonoidAlgebra K G) (h : e*e=e) :
    e * (mirror e * mirror e) = e * adjG e * e ∧
    mirror e * mirror e * e = e * adjG e * e := by
  have h' := congrArg adjG h
  rw [adjMul] at h'
  have i : e * mirror e = e * adjG e := by
    rw [mirror, mul_sub, mul_add, h, mul_one]; abel
  have j : adjG e * mirror e = adjG e * e := by
    rw [mirror, mul_sub, mul_add, h', mul_one]; abel
  have k : mirror e * e = adjG e * e := by
    rw [mirror, sub_mul, add_mul, h, one_mul]; abel
  have l : mirror e * adjG e = e * adjG e := by
    rw [mirror, sub_mul, add_mul, h', one_mul]; abel
  exact ⟨by rw [← mul_assoc, i, mul_assoc, j, mul_assoc],
    by rw [mul_assoc, k, ← mul_assoc, l]⟩

theorem stepComm (e : MonoidAlgebra K G) (h : e*e=e) (t : ℝ) :
    Commute e (stepG e t) := by
  unfold Commute SemiconjBy
  rw [stepG, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    (mirrorSquare e h).1, (mirrorSquare e h).2]

theorem stepContract (e : MonoidAlgebra K G) (h : e*e=e) {t : ℝ} (ht : 0 < t)
    (hb : ∀ x, t * energy (mirror e * x) ≤ energy x) (x : MonoidAlgebra K G) :
    energy (stepG e t * x) ≤ (1-t) * energy x := by
  have z : traceG (adjG x * (mirror e * (mirror e * x))) = (energy (mirror e * x) : K) := by
    rw [← traceReal, adjMul, adjMirror, mul_assoc]
  rw [stepG, sub_mul, one_mul, smul_mul_assoc, mul_assoc, energySub, energyScale,
    mul_smul_comm, traceScale, z, RCLike.re_ofReal_mul, RCLike.ofReal_re]
  linarith [mul_le_mul_of_nonneg_left (hb (mirror e * x)) ht.le,
    mul_le_mul_of_nonneg_left (mirrorExpands e x h) ht.le]

theorem stepExists (e : MonoidAlgebra K G) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ x, t * energy (mirror e * x) ≤ energy x := by
  obtain ⟨C, hc, b⟩ := energyBound (mirror e)
  have p : 0 < C := by linarith
  exact ⟨C⁻¹, inv_pos.mpr p, inv_le_one_of_one_le₀ hc, fun x =>
    (inv_mul_le_iff₀ p).mpr (b x)⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
