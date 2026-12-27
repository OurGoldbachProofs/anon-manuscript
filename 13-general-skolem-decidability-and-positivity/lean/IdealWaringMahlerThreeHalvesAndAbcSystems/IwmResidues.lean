module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCarry
public import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem same_parity_step (m l d : ℕ) :
    m ≡ l [MOD 2^(d+1)] ↔ m%2 = l%2 ∧ jump m ≡ jump l [MOD 2^d] := by
  rw [pow_succ']
  have link (h : m%2 = l%2) : m ≡ l [MOD 2*2^d] ↔ jump m ≡ jump l [MOD 2^d] := by
    constructor
    · intro he
      apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
      rw [jump_spec, jump_spec, h]
      exact (he.mul_left 3).add_right _
    · intro he
      have hm := he.mul_left' 2
      rw [jump_spec, jump_spec, h] at hm
      have cop : (2*2^d).Coprime 3 := by
        rw [← pow_succ']
        exact Nat.Coprime.pow_left _ (by decide)
      exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hm)
  constructor
  · intro h
    have he : m%2 = l%2 := h.of_dvd (dvd_mul_right _ _)
    exact ⟨he,(link he).mp h⟩
  · exact fun h => (link h.1).mpr h.2

theorem binary_coding (m l d : ℕ) :
    m ≡ l [MOD 2^d] ↔ ∀ i < d, bit m i = bit l i := by
  induction d generalizing m l with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ d ih =>
    rw [same_parity_step, ih]
    constructor
    · rintro ⟨he,h⟩ (_|i) hi
      · exact he
      · simpa only [bit,path_shift] using h i (by omega)
    · intro h
      refine ⟨h 0 (by omega),fun i hi => ?_⟩
      simpa only [bit,path_shift] using h (i+1) (by omega)

theorem parity_injective {m l : ℕ} (h : bit m = bit l) : m = l := by
  let d := max m l
  have he := (binary_coding m l d).mpr (by rw [h]; simp)
  exact he.eq_of_lt_of_lt ((le_max_left _ _).trans_lt Nat.lt_two_pow_self)
    ((le_max_right _ _).trans_lt Nat.lt_two_pow_self)

end Iwm
