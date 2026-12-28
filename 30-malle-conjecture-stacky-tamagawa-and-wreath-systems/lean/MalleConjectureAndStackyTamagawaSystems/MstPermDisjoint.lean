import MalleConjectureAndStackyTamagawaSystems.MstPermEquivariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β]

theorem permIndex_sumCongr (g : Equiv.Perm α) (h : Equiv.Perm β) :
    permIndex (Equiv.sumCongr g h) = permIndex g + permIndex h := by
  apply Nat.cast_injective (R := ℚ)
  rw [permIndex_sum, Fintype.sum_sum_type, Nat.cast_add, permIndex_sum, permIndex_sum]
  have hL : Function.Semiconj Sum.inl g (Equiv.sumCongr g h) := fun _ => rfl
  have hR : Function.Semiconj Sum.inr h (Equiv.sumCongr g h) := fun _ => rfl
  congr 1
  · exact Finset.sum_congr rfl fun x _ =>
      congrArg cycleShare (perm_period_embedding hL Sum.inl_injective x)
  · exact Finset.sum_congr rfl fun x _ =>
      congrArg cycleShare (perm_period_embedding hR Sum.inr_injective x)

theorem permOrbitCount_sumCongr (g : Equiv.Perm α) (h : Equiv.Perm β) :
    permOrbitCount (Equiv.sumCongr g h) = permOrbitCount g + permOrbitCount h := by
  have he := permIndex_add_orbits (Equiv.sumCongr g h)
  rw [Fintype.card_sum, permIndex_sumCongr] at he
  have := permIndex_add_orbits g
  have := permIndex_add_orbits h
  omega

end MalleConjectureAndStackyTamagawaSystems
