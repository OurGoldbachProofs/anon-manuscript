import PoissonMaster.MultiJump.TransferBridge
import PoissonMaster.MultiJump.ReflectionBridge
import PoissonMaster.MultiPacket.Proportions
import PoissonMaster.JointMargins
import PoissonMaster.CertifiedTransfer
import PoissonMaster.WickTransfer
import PoissonMaster.GaussQuadrature
import PoissonMaster.SignMain
import PoissonMaster.ReflectionBudget
import PoissonMaster.EventTiers
import PoissonMaster.IntegratedKernel
import PoissonMaster.SchurTrials

namespace PoissonMaster
open Filter
variable {τ : Type*} {κ : τ → Type*} [∀ j, Fintype (κ j)]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {W : ∀ j, WickSystem (κ j) Ω}
    {T : ∀ j, Test (κ j)} {F : ∀ j, Formula (W j) (T j)}

/-- The transfer for each certified family together with the exact free wall
and the continuous weighted Schur estimate. -/
theorem masterSummary (H : ∀ j, (F j).Truncation) {l : Filter τ} [l.NeBot]
    {R : Ray} {D : MarkedLaw (R.c*R.c)}
    (limits : WickIntegrals T R l D)
    (family : R = Ray.mixed ∨ R = Ray.cubic ∨ R = Ray.evenSO ∨ R = Ray.symplectic) :
    PositiveProportion H ∧ wall 2/(2-2*wall 2) = 1/Real.sqrt 6 ∧
    (∀ {a : ℝ → ℝ}, Schur.Admissible a → ∀ s ∈ Set.Icc (0:ℝ) 1,
      (∫ y in s..1, (1-y)*Schur.q a y) ≤ (Schur.D s - 8/10000)*(1-s)^2) :=
  ⟨markedMaster H limits family, soExponent, fun h _ hs => Schur.integral_bound h hs⟩

end PoissonMaster
