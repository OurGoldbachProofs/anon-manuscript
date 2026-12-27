import SerreConjectureIITrialityAndExceptional.SctCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]
variable {A : Type} [Ring A] [Algebra K A]
variable (C : Cubic K A)


theorem block (r u v w : K) (hr : r * u = 1) (hv : v * w = r) (a b c : A) :
    r • C.adj (u • C.adj a - b*c) - (v • C.adj c - a*b) * (w • C.adj b - c*a) =
    (u * C.N a + w * C.N b + v * C.N c - C.tr (a*b*c)) • a := by
  have e : r * (u ^ 2 * C.N a) = u * C.N a := by
    linear_combination (u * C.N a) * hr
  rw [C.mixed, C.rev, sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, ← mul_assoc (C.adj c), C.mulL,
    mul_assoc a b (C.adj b), C.mulR, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_assoc a b (c*a), ← mul_assoc b c a, ← mul_assoc a (b*c), ← mul_assoc a b c,
    smul_smul v w, hv, smul_sub, smul_add, smul_add, smul_smul r (u ^ 2 * C.N a),
    e, smul_smul r u, hr, one_smul, smul_smul r (u * _), ← mul_assoc r u, hr, one_mul]
  module

end SerreConjectureIITrialityAndExceptional.Tits
