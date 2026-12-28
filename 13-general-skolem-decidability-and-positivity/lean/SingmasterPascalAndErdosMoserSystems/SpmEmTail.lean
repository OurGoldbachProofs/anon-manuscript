module

public import SingmasterPascalAndErdosMoserSystems.SpmEmBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem residue_sum {m p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : ¬ p - 1 ∣ k) :
    (powers m k : ZMod p) = (powers (m % p) k : ZMod p) := by
  have hm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  conv_lhs => rw [hm, powers_cast, Finset.sum_range_add, ← powers_cast,
    prime_blocks hp (dvd_mul_right p (m / p)) hk, ite_eq_right hd]
  simp [powers_cast]

theorem half_residue {m p : ℕ} (hp : 1 < p) (hd : p ∣ m)
    (hm : Odd m) : ((m + 1) / 2) % p = (p + 1) / 2 := by
  obtain ⟨u, rfl⟩ := hd
  have hu : Odd u := (Nat.odd_mul.mp hm).2
  obtain ⟨v, rfl⟩ := hu
  have he : (p * (2 * v + 1) + 1) / 2 = (p + 1) / 2 + p * v := by
    rw [show p * (2 * v + 1) + 1 = p + 1 + 2 * (p * v) by ring]
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Spm.Em
