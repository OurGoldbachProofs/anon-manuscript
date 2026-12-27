import SerreConjectureIITrialityAndExceptional.SctParaHurwitz
import SerreConjectureIITrialityAndExceptional.SctAlbertAdjoint
import SerreConjectureIITrialityAndExceptional.SctHermitianTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)

theorem albertDimension : Module.finrank K (Herm.H K (O K)) = 27 := by
  simp [Herm.H, O, Module.finrank_prod]

theorem springer (h : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p q r : K) (hp : p*q*r = 1) (X : Herm.H K (O K)) :
    let S := paraHurwitz a b c h ha hb hc
    Herm.sharp S p q r (Herm.sharp S p q r X) = Herm.norm S p q r X • X ∧
    Herm.trace S p q r (Herm.sharp S p q r X) X = 3 * Herm.norm S p q r X :=
  ⟨Herm.adjoint _ p q r hp X, Herm.euler _ p q r hp X⟩

end SerreConjectureIITrialityAndExceptional.Oct
