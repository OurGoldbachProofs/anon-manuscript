import SerreConjectureIITrialityAndExceptional.SctPrimeBudget
import SerreConjectureIITrialityAndExceptional.SctInterfaces
import SerreConjectureIITrialityAndExceptional.SctRelatedTriples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Assembly

theorem primary {T A : Type} [AddCommGroup A] (D : Interfaces.Transfer T A) (x : T)
    (d : Interfaces.Packet D x (E8.budget 0))
    (e : Interfaces.Packet D x (E8.budget 6))
    (a : Interfaces.Packet D x (E8.budget 4)) : x = D.point :=
  Interfaces.descent D x _ _ _ E8.sharpCover.1 d e a

theorem cubic {T G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (D : Interfaces.CubicDescent T G) (S : SymCompAlgebra K V) (x : T)
    (f g h : V ≃ₗ[K] V) (e : S.Related f g h)
    (comparison : S.Related f g h → S.Related g h f → S.Related h f g → D.split x)
    (lang : ∀ a, a * D.theta a * D.theta (D.theta a) = 1 → ∃ b, a = b⁻¹ * D.theta b) :
    x = D.point := by
  have t := S.rotate _ _ _ e
  exact Interfaces.triality D x (comparison e t (S.rotate _ _ _ t)) lang

end SerreConjectureIITrialityAndExceptional.Assembly
