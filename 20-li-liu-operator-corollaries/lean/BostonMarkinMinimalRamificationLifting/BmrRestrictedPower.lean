import BostonMarkinMinimalRamificationLifting.BmrPrincipalUnits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

theorem z_power (p : ℕ) [Fact p.Prime] [CharP (Magnus R ι c) p]
    {u : (Magnus R ι c)ˣ} (h : u ∈ zassenhaus R ι c n) :
    u^p ∈ zassenhaus R ι c (p*n) := by
  have he := add_pow_char_of_commute p (Commute.one_right (u.val-1))
  rw [sub_add_cancel, one_pow] at he
  rw [z_mem,Units.val_pow_eq_pow_val,he,add_sub_cancel_right]
  exact filtered_pow ((z_mem _).mp h) p

theorem z_power_iterate (p : ℕ) [Fact p.Prime] [CharP (Magnus R ι c) p]
    {u : (Magnus R ι c)ˣ} (h : u ∈ zassenhaus R ι c n) (k : ℕ) :
    u^(p^k) ∈ zassenhaus R ι c (p^k*n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul, mul_comm (p^k), mul_assoc]
    exact z_power p ih

theorem unit_p_group (p : ℕ) [Fact p.Prime] [CharP (Magnus R ι c) p] :
    IsPGroup p (zassenhaus R ι c 1) := by
  rw [isPGroup_iff_pow_pow_eq_one]
  intro u
  refine ⟨c, Subtype.ext ?_⟩
  have h := z_power_iterate p u.property c
  have hp : c < p^c * 1 :=
    by rw [mul_one]; exact Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt
  rw [z_end hp] at h
  exact Subgroup.mem_bot.mp h

end BostonMarkinMinimalRamificationLifting

end
