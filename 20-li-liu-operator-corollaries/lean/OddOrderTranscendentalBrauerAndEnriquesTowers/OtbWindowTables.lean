import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Window


variable {m k : ℕ} [NeZero m]

/-- The exact embedding c ↦ c/m in the rational circle. -/
def fraction (m : ℕ) [NeZero m] : ZMod m →+ AddCircle (1 : ℚ) :=
  ZMod.lift m ⟨AddMonoidHom.mk' (fun j => ↑(j / m : ℚ)) (by simp [add_div]),
    by simp⟩

theorem fraction_val (c : ZMod m) : fraction m c = ↑(c.val / m : ℚ) := by
  have h (j : ℤ) : fraction m (j : ZMod m) = ↑(j / m : ℚ) := by simp [fraction]
  simpa using h c.val

theorem fraction_injective (m : ℕ) [NeZero m] : Function.Injective (fraction m) := by
  intro x y hxy
  have h : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [fraction_val, fraction_val, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj₀ h.ne', Nat.cast_inj, (ZMod.val_injective m).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one h, Nat.cast_lt] using ZMod.val_lt _⟩

end Window
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
