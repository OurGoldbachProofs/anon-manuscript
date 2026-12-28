import LabuteMildnessAndTameGaloisSystems.LmtTwinMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c m d : ℕ}

def clockMap : twin p c m d →* Multiplicative (ZMod (p^m)) :=
  (MonoidHom.snd _ _).comp toMarks

theorem clock_whole (p c m d : ℕ) [Fact p.Prime] :
    Function.Surjective (clockMap (p := p) (c := c) (m := m) (d := d)) := by
  intro a
  let y := inertia p c m (d := d) (some none)
  have h : clockMap y = Multiplicative.ofAdd 1 := rfl
  have powers (n : ℕ) : ((clockMap (y^n)).toAdd : ZMod (p^m)) = n := by
    induction n with
    | zero => rw [pow_zero, map_one, Nat.cast_zero]; rfl
    | succ n ih =>
      rw [pow_succ, map_mul, h, Nat.cast_succ]
      exact congrArg (· + 1) ih
  exact ⟨y ^ a.toAdd.val, Multiplicative.toAdd.injective
    ((powers _).trans (ZMod.natCast_zmod_val a.toAdd))⟩

theorem twin_size (p c m d : ℕ) [Fact p.Prime] : p^m ≤ Nat.card (twin p c m d) := by
  have h := Nat.card_le_card_of_surjective _ (clock_whole p c m d)
  change Nat.card (ZMod (p^m)) ≤ _ at h
  rwa [Nat.card_zmod] at h


theorem twin_unbounded (p c d bound : ℕ) [Fact p.Prime] :
    ∃ m, bound < Nat.card (twin p c m d) :=
  ⟨bound, lt_of_lt_of_le (Nat.lt_two_pow_self)
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le bound).trans (twin_size p c bound d))⟩

end LabuteMildnessAndTameGaloisSystems

end
