import LabuteMildnessAndTameGaloisSystems.LmtTwinMaps
import LabuteMildnessAndTameGaloisSystems.LmtTwinGeneration
import LabuteMildnessAndTameGaloisSystems.LmtRankEquality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem twin_ranks (p c m d : ℕ) [Fact p.Prime] :
    Group.rank (twin p c m d) = d+2 ∧
    Group.rank (Group.Abelianization (twin p c m d)) = d+2 := by
  let f : twin p c m d →* Multiplicative (Places d → ZMod p) :=
    (MonoidHom.fst _ _).comp toMarks
  have h := exact_rank f (fun i => ⟨inertia p c m i,rfl⟩)
    (by rw [places_card]; exact twin_upper_rank p c m d)
  rwa [places_card] at h

end LabuteMildnessAndTameGaloisSystems

end
