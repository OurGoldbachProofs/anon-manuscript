import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

theorem stepTrace (e : MonoidAlgebra K G) (h : e*e=e) (t : ℝ) (n : ℕ) :
    let r := stepG e t ^ n
    traceG (e * stepG e t ^ (2*n+2)) =
      traceG (e * stepG e t ^ (2*n)) -
      ((2*t*energy (e*r) - t^2*energy (mirror e*(e*r)) : ℝ) : K) := by
  intro r
  have c := (stepComm e h t).pow_right n
  have s : adjG r = r := by
    unfold r
    clear c
    induction n with
    | zero => rw [pow_zero, adjOne]
    | succ n ih => rw [pow_succ, adjMul, stepAdj, ih, ← pow_succ', pow_succ]
  have rr : stepG e t ^ (2*n) = r*r := by rw [two_mul, pow_add]
  have z : stepG e t ^ (2*n+2) = stepG e t * stepG e t * (r*r) := by
    rw [Nat.add_comm, pow_add, pow_two, rr]
  rw [z, rr, ← mul_assoc e, ← mul_assoc e, stepG]
  simp only [sub_mul, mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, traceSub, traceScale,
    momentPair e r h s c, momentQuad e r h s c]
  push_cast
  ring

theorem iterTrace (e : MonoidAlgebra K G) (h : e*e=e) {t : ℝ} (ht : 0 < t)
    (hb : ∀ x, t * energy (mirror e * x) ≤ energy x) (n : ℕ) :
    ∃ d : ℝ, t * energy e ≤ d ∧ traceG (e * stepG e t ^ (2*n+2)) = traceG e - (d : K) := by
  induction n with
  | zero =>
    refine ⟨2*t*energy e - t^2*energy (mirror e*e), ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (hb e) ht.le]
    · rw [stepTrace e h, Nat.mul_zero, pow_zero, mul_one]
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    let x := e * stepG e t ^ (n+1)
    refine ⟨d+(2*t*energy x - t^2*energy (mirror e*x)), ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (hb x) ht.le, mul_nonneg ht.le (energyNonneg x)]
    · rw [stepTrace e h, show 2*(n+1)=2*n+2 by omega, he, RCLike.ofReal_add, sub_add_eq_sub_sub]

end KaplanskyCharZeroAndTorsionFreeGroupRings
