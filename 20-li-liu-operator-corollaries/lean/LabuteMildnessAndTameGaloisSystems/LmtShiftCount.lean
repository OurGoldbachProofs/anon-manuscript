import LabuteMildnessAndTameGaloisSystems.LmtWordFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type} {w : A → ℕ} {W : J → List A}

def series (w : A → ℕ) (W : J → List A) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (Slice w W n) : ℤ)

theorem shift_count (w : A → ℕ) (W : J → List A) (n d : ℕ) :
    (Nat.card (Shifted w W n d) : ℤ) =
      PowerSeries.coeff n (PowerSeries.X ^ d * series w W) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [series,PowerSeries.coeff_mk]
    have e : Shifted w W n d = Slice w W (n-d) := by
      unfold Shifted Slice
      congr 1
      funext s
      exact propext (and_congr_right fun _ => by omega)
    rw [e]
  · have : IsEmpty (Shifted w W n d) := ⟨fun s => by have := s.property.2; omega⟩
    simp

theorem unit_count (n : ℕ) :
    (Nat.card (EmptyAt n) : ℤ) = PowerSeries.coeff n 1 := by
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨(),h⟩⟩⟩,Nat.cast_one]
  · have : IsEmpty (EmptyAt n) := ⟨fun u => h u.property⟩
    simp

end LabuteMildnessAndTameGaloisSystems

end
