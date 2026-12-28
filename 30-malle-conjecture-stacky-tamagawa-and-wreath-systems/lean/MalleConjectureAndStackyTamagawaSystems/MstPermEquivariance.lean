import MalleConjectureAndStackyTamagawaSystems.MstPermWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*}

theorem perm_period_map_dvd {g : Equiv.Perm α} {h : Equiv.Perm β} {f : α → β}
    (hf : Function.Semiconj f g h) (x : α) :
    Function.minimalPeriod h (f x) ∣ Function.minimalPeriod g x :=
  ((Function.isPeriodicPt_minimalPeriod g x).map hf).minimalPeriod_dvd

theorem perm_period_embedding {g : Equiv.Perm α} {h : Equiv.Perm β} {f : α → β}
    (hf : Function.Semiconj f g h) (hi : Function.Injective f) (x : α) :
    Function.minimalPeriod h (f x) = Function.minimalPeriod g x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  refine ⟨fun hx => hi ?_, fun hx => hx.map hf⟩
  exact (hf.iterate_right n x).trans hx

variable [Fintype α] [Fintype β]

theorem permIndex_transport {g : Equiv.Perm α} {h : Equiv.Perm β} (e : α ≃ β)
    (he : Function.Semiconj e g h) : permIndex h = permIndex g := by
  apply Nat.cast_injective (R := ℚ)
  rw [permIndex_sum, permIndex_sum, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl (fun x _ => congrArg cycleShare (perm_period_embedding he e.injective x))

theorem permIndex_conj (g h : Equiv.Perm α) :
    permIndex (h * g * h⁻¹) = permIndex g := by
  apply permIndex_transport h
  intro x
  simp

end MalleConjectureAndStackyTamagawaSystems
