module

public import SingmasterPascalAndErdosMoserSystems.SpmEmMinus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem local_fermat {m n k p c : ℕ} (hp : Nat.Prime p) (hd : p ∣ n)
    (hk : 0 < k) (hc : ¬ p ∣ c) (hm : ¬p ∣ m)
    (he : (powers n k : ZMod p) = (c : ZMod p) * (m : ZMod p) ^ k) :
    p - 1 ∣ k ∧ ((n / p : ℕ) : ZMod p) + c = 0 ∧ ¬ p * p ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hmn := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  have hne : (powers n k : ZMod p) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff c p).mp hc) (pow_ne_zero _ hmn)
  have ht := local_test hp hd hk hne
  have hpw : (m : ZMod p) ^ k = 1 := by
    obtain ⟨r, hr⟩ := ht.1
    rw [hr, pow_mul, ZMod.pow_card_sub_one_eq_one hmn, one_pow]
  rw [he, hpw, mul_one] at ht
  exact ht

theorem reflect_odd {n p k : ℕ} (hd : p ∣ 2 * n + 1) (hk : Even k) (hp : 0 < k) :
    (powers (2 * n + 1) k : ZMod p) = 2 * (powers (n + 1) k : ZMod p) := by
  have h0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have href : (∑ j ∈ Finset.range n, ((n + 1 + j : ℕ) : ZMod p) ^ k) =
      ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ZMod p) ^ k := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => ((j + 1 : ℕ) : ZMod p) ^ k) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have he : ((n + 1 + j : ℕ) : ZMod p) = -((n - 1 - j + 1 : ℕ) : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
        show n + 1 + j + (n - 1 - j + 1) = 2 * n + 1 by omega]
      exact h0
    rw [he, hk.neg_pow]
  rw [show 2 * n + 1 = n + 1 + n by omega, powers_cast, Finset.sum_range_add, href,
    powers_cast, Finset.sum_range_succ', Nat.cast_zero, zero_pow hp.ne', add_zero, two_mul]

end Spm.Em
