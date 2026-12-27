import ListEdgeColoringPfaffianAndBurnsideSystems.LecMixedPartner
import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassSide

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {p : ℕ}

variable {a b t : F p} {c : Board p}

theorem zero_translation (i : V p) : shift 0 0 i = i := by
  cases i <;> simp

theorem no_pure_palette (h : Stable 0 0 t c) : t = 0 := by
  obtain ⟨j, hj⟩ := (row c (.inl 0)).surjective (.inl 0)
  have eq := h (.inl 0) j
  rw [zero_translation, zero_translation, hj, shift_l, add_zero] at eq
  exact (Sum.inl.inj eq).symm

/-- If colours do not move, translation takes the edge (-a,0)
to the incident edge (0,a) of the very same colour. -/
theorem left_fixed_of_palette [Fact p.Prime] (hp : Odd p) (h : Stable a b 0 c) :
    a = 0 := by
  have eq := h (.inl (-a)) (.inl 0)
  rw [shift_l, shift_l, add_neg_cancel, add_zero, zero_translation,
    flip c (.inl (-a))] at eq
  exact no_opposite hp (Sum.inl.inj ((row c (.inl 0)).injective eq)).symm

theorem support [Fact p.Prime] (hp : Odd p) (h : Stable a b t c) :
    (a = 0 ∧ b = 0 ∧ t = 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0) := by
  have hab := axes_excluded hp h
  by_cases ha : a = 0
  · have hb := hab.mp ha
    subst a b
    exact .inl ⟨rfl, rfl, no_pure_palette h⟩
  refine .inr ⟨ha, mt hab.mpr ha, ?_⟩
  rintro rfl
  exact ha (left_fixed_of_palette hp h)

end Lec.Layers
