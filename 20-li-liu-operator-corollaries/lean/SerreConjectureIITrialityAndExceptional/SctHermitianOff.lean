import SerreConjectureIITrialityAndExceptional.SctHermitian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


theorem offSharp (p q r a b c : K) (h : p*q*r = 1) (x y z : V) :
    off S p (b*c - q*r*S.n x) (off S p a x y z) (off S q b y z x) (off S r c z x y) =
      cubic S p q r a b c x y z • x := by
  have e : p • (q • (r • S.mul (S.mul z x) (S.mul x y))) = S.mul (S.mul z x) (S.mul x y) := by
    rw [smul_smul, smul_smul, h, one_smul]
  unfold off cubic
  simp only [sub_eq_add_neg, ← neg_smul, S.addL, S.addR, S.smulL, S.smulR, smul_add]
  rw [e, S.mixed, S.right, S.left]
  match_scalars <;> first | ring1 | linear_combination (S.n x) * h

end SerreConjectureIITrialityAndExceptional.Herm
