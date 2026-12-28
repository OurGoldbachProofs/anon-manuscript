import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

def clockMap : model c m d →* Multiplicative (ZMod (2^m)) :=
  (MonoidHom.snd _ _).comp toMarks

theorem clock_whole (c m d : ℕ) :
    Function.Surjective (clockMap (c := c) (m := m) (d := d)) := by
  intro a
  let y := inertia c m (d := d) (some none)
  have h : clockMap y = Multiplicative.ofAdd 1 := rfl
  have powers (n : ℕ) : ((clockMap (y^n)).toAdd : ZMod (2^m)) = n := by
    induction n with
    | zero => rw [pow_zero, map_one, Nat.cast_zero]; rfl
    | succ n ih =>
      rw [pow_succ, map_mul, h, Nat.cast_succ]
      exact congrArg (· + 1) ih
  exact ⟨y ^ a.toAdd.val, Multiplicative.toAdd.injective
    ((powers _).trans (ZMod.natCast_zmod_val a.toAdd))⟩

theorem model_size (c m d : ℕ) : 2^m ≤ Nat.card (model c m d) := by
  have h := Nat.card_le_card_of_surjective _ (clock_whole c m d)
  change Nat.card (ZMod (2^m)) ≤ _ at h
  rwa [Nat.card_zmod] at h

theorem model_unbounded (c d bound : ℕ) : ∃ m, bound < Nat.card (model c m d) :=
  ⟨bound, lt_of_lt_of_le (Nat.lt_two_pow_self) (model_size c bound d)⟩

end BostonMarkinMinimalRamificationLifting

end
