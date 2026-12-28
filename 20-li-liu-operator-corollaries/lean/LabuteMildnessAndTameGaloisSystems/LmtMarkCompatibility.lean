import LabuteMildnessAndTameGaloisSystems.LmtResidueMaps
import LabuteMildnessAndTameGaloisSystems.LmtTwinGeneration
import LabuteMildnessAndTameGaloisSystems.LmtTwinMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c d m : ℕ}

theorem on_letters {A : Type} [Group A] (f g : twin p c m d →* A)
    (he : ∀ i, f (inertia p c m i) = g (inertia p c m i)) (a : twin p c m d) :
    f a = g a := by
  have h : a ∈ Subgroup.closure (Set.range (inertia p c m (d := d))) := by
    rw [twin_generates]
    exact Subgroup.mem_top _
  induction h using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact he i
  | one => rw [map_one,map_one]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv a _ ha => rw [map_inv,map_inv,ha]

theorem coupled (h : 0 < c) (a : twin p c m d) :
    baseChar p h (toLong a) = slopeChar p (by decide : 0 < 3) (toShort a) ∧
    baseChar p (by decide : 0 < 3) (toShort a) = slopeChar p h (toLong a) := by
  constructor
  · apply on_letters ((baseChar p h).comp toLong) ((slopeChar p (by decide : 0 < 3)).comp toShort)
    rintro (_|(_|i))
    all_goals apply Multiplicative.toAdd.injective
    · change reduce p h 1 = reduce p (by decide : 0 < 3) 1
      rw [map_one,map_one]
    all_goals change reduce p h 0 = reduce p (by decide : 0 < 3) 0; rw [map_zero,map_zero]
  · apply on_letters ((baseChar p (by decide : 0 < 3)).comp toShort) ((slopeChar p h).comp toLong)
    rintro (_|(_|i))
    all_goals apply Multiplicative.toAdd.injective
    · change reduce p (by decide : 0 < 3) 0 = reduce p h 0
      rw [map_zero,map_zero]
    · change reduce p (by decide : 0 < 3) 1 = reduce p h 1
      rw [map_one,map_one]
    · change reduce p (by decide : 0 < 3) 0 = reduce p h 0
      rw [map_zero,map_zero]

end LabuteMildnessAndTameGaloisSystems

end
