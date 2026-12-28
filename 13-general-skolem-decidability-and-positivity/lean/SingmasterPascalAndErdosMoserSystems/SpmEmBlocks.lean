module

public import SingmasterPascalAndErdosMoserSystems.SpmEmEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem block_sum {R : Type*} [CommSemiring R] (n t k : ℕ) :
    (powers (n * t) k : R) =
      ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range n, ((n : R) * j + i) ^ k := by
  induction t with
  | zero => simp [powers]
  | succ t ih =>
    rw [Nat.mul_succ, powers_cast, Finset.sum_range_add, ← powers_cast,
      ih, Finset.sum_range_succ]
    simp

theorem full_blocks {n M : ℕ} (hd : M ∣ n) (k : ℕ) :
    (powers n k : ZMod M) = (n / M : ℕ) * (powers M k : ZMod M) := by
  conv_lhs => rw [← Nat.mul_div_cancel' hd, block_sum]
  simp [powers_cast]

theorem prime_period {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    (powers p k : ZMod p) = if p - 1 ∣ k then -1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [powers_cast, Finset.sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow hk.ne', zero_add]
  have bij : (∑ i ∈ Finset.Ico 1 p, (i : ZMod p) ^ k) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
    refine Finset.sum_bij'
      (fun i hi => Units.mk0 (i : ZMod p) (mt (ZMod.natCast_eq_zero_iff i p).mp
        (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)))
      (fun u _ => (u : ZMod p).val) (fun _ _ => Finset.mem_univ _)
      (fun u _ => Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero),
        ZMod.val_lt _⟩)
      (fun i hi => ?_) (fun u _ => Units.ext (ZMod.natCast_zmod_val _)) (fun _ _ => rfl)
    simp [ZMod.val_cast_of_lt (Finset.mem_Ico.mp hi).2]
  rw [bij, FiniteField.sum_pow_units, ZMod.card]

theorem prime_blocks {p n k : ℕ} (hp : Nat.Prime p) (hd : p ∣ n) (hk : 0 < k) :
    (powers n k : ZMod p) = (n / p : ℕ) * (if p - 1 ∣ k then -1 else 0) := by
  rw [full_blocks hd, prime_period hp hk]

theorem local_test {n p k : ℕ} (hp : Nat.Prime p) (hd : p ∣ n) (hk : 0 < k)
    (hn : (powers n k : ZMod p) ≠ 0) :
    p - 1 ∣ k ∧ (n / p : ℕ) + (powers n k : ZMod p) = 0 ∧ ¬ p * p ∣ n := by
  rw [prime_blocks hp hd hk] at hn ⊢
  split at hn
  next h =>
    refine ⟨h, by simp [h], fun hpp => ?_⟩
    apply hn
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr ((Nat.dvd_div_iff_mul_dvd hd).mpr hpp), zero_mul]
  next => simp at hn

end Spm.Em
