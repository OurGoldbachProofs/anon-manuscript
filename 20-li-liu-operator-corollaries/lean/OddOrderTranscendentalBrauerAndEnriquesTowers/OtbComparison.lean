import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Comparison

theorem constantSum (f : Profile) : total (globalTrace f) = 0 := by
  unfold globalTrace total
  rw [Finsupp.sum_sub_index (by intros; rfl),Finsupp.sum_single_index (by rfl),sub_self]

variable {X B Y T : Type} [AddCommGroup T]

def orthogonal (eval : B → X → Profile) : Set X := {x | ∀ b, total (eval b x) = 0}

def survives {F : Type} (G : Lefschetz F X) : Set X :=
  {x | ∀ t, ∃ d, ∃ y : G.Lift t d, G.map t d y = x ∧ y ∈ orthogonal (G.eval t d)}

theorem liftAll {F : Type} (G : Lefschetz F X) (z : F) :
    G.inclusion z ∈ survives G := by
  intro t
  obtain ⟨d,b⟩ := G.twistAtPoint t
  refine ⟨d,G.fibreProduct t d b z,G.cartesian t d b z,?_⟩
  intro c
  rw [G.compare,constantSum]

end Comparison

end OddOrderTranscendentalBrauerAndEnriquesTowers
