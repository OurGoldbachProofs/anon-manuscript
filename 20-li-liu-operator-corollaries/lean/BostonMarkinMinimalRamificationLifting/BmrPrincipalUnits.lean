import BostonMarkinMinimalRamificationLifting.BmrZassenhaus
import BostonMarkinMinimalRamificationLifting.BmrAugmentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

theorem z_unit (u : (Magnus R ι c)ˣ) : u ∈ zassenhaus R ι c 1 ↔ constantTerm u.val = 1 := by
  rw [z_mem, augmentation_ideal, map_sub, map_one, sub_eq_zero]

theorem z_cover (x : Magnus R ι c) (h : constantTerm x = 1) :
    ∃ u : zassenhaus R ι c 1, u.val.val = x := by
  obtain ⟨u,rfl⟩ := unit_lift h
  exact ⟨⟨u,(z_unit u).mpr h⟩,rfl⟩

theorem z_end (hc : c < n) : zassenhaus R ι c n = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  exact Subgroup.mem_bot.mpr (Units.ext (sub_eq_zero.mp
    (vanishing_layer ((z_mem _).mp hu) hc)))

end BostonMarkinMinimalRamificationLifting

end
