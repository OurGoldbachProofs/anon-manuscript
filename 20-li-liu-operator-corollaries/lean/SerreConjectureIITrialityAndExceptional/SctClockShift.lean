import SerreConjectureIITrialityAndExceptional.SctPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

theorem move : X K = mono z 1 0 0 := by
  rw [shift]
  ext i j
  simp [mono,phaseZero]

theorem powers (h : z ^ 5 = 1) (a b : I) (k : ℕ) (hab : b*a = 0) :
    mono z a b 0 ^ k = mono z (k*a) (k*b) 0 := by
  induction k with
  | zero => simp [unit]
  | succ k ih =>
    rw [pow_succ,ih,product z h,mul_assoc,hab]
    simp [add_mul]

theorem fifthPowers (h : z ^ 5 = 1) : X K ^ 5 = 1 ∧ Z z ^ 5 = 1 := by
  rw [move z, clock, powers z h _ _ _ (by decide), powers z h _ _ _ (by decide)]
  exact ⟨unit z,unit z⟩

theorem heisenberg (h : z ^ 5 = 1) : Z z * X K = z • (X K * Z z) := by
  rw [move z,clock,product z h,product z h]
  ext i j
  simp [mono,phaseAdd z h,phaseOne,mul_comm]

theorem special (h : z ^ 5 = 1) : (X K).det = 1 ∧ (Z z).det = 1 := by
  constructor
  · simp [X,Equiv.Perm.sign_symm]
  · simp [Z, Matrix.det_diagonal, Fin.prod_univ_succ, phase]
    linear_combination (z^5+1)*h

theorem liftSpecial (h : z ^ 5 = 1) (a b c : I) : (mono z a b c).det = 1 := by
  have f : mono z a b c = phase z c • (X K ^ a.val * Z z ^ b.val) := by
    rw [move z,clock,powers z h _ _ _ (by decide),powers z h _ _ _ (by decide),product z h]
    ext i j
    simp [mono,phaseAdd z h,mul_comm]
  rw [f,Matrix.det_smul,Matrix.det_mul,Matrix.det_pow,Matrix.det_pow,(special z h).1,
    (special z h).2,Fintype.card_fin,phase,← pow_mul,mul_comm c.val,pow_mul,h]
  simp

end SerreConjectureIITrialityAndExceptional.Five
