module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReflect
public import SingmasterPascalAndErdosMoserSystems.SpmEmResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Solution.plus {m k : ℕ} (h : Solution m k) : Local ((m + 1) / 2) 1 k := by
  intro p hp hd
  have hr := h.mod_eight
  have he : m + 1 = 2 * ((m + 1) / 2) := by omega
  by_cases h2 : p = 2
  · subst p
    refine ⟨one_dvd k, ?_, by omega⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    omega
  have hd' : p ∣ m + 1 := by
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  have hnn : ¬ p ∣ 2 := fun hx => h2 ((Nat.dvd_prime Nat.prime_two).mp hx |>.resolve_left hp.ne_one)
  have hm : ¬ p ∣ m := fun hm => hp.not_dvd_one ((Nat.dvd_add_right hm).mp hd')
  have hpow : (powers (m + 1) k : ZMod p) = ((2 : ℕ) : ZMod p) * (m : ZMod p) ^ k := by
    rw [h.plus_sum, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨hper, hq, hsq⟩ := local_fermat hp hd' h.2.1 hnn hm hpow
  refine ⟨hper, ?_, fun hpp => hsq (hpp.trans (show (m + 1) / 2 ∣ m + 1 from ⟨2, by rw [mul_comm]; exact he⟩))⟩
  let : Fact p.Prime := ⟨hp⟩
  apply mul_left_cancel₀ (mt (ZMod.natCast_eq_zero_iff 2 p).mp hnn)
  rw [mul_zero, mul_add, Nat.cast_one, mul_one, ← Nat.cast_mul, ← Nat.mul_div_assoc _ hd, ← he]
  exact hq

theorem Solution.plus_full {m k p : ℕ} (h : Solution m k) (hp : Nat.Prime p) (hd : p ∣ m + 1) :
    p - 1 ∣ k ∧ (((m + 1) / p : ℕ) : ZMod p) + 2 = 0 := by
  have hr := h.mod_eight
  have he : m + 1 = 2 * ((m + 1) / 2) := by omega
  have ht : p ∣ (m + 1) / 2 := by
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with h2 | h' 
    · have := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one
      subst p
      omega
    exact h'
  have hc := h.plus p hp ht
  refine ⟨hc.1, ?_⟩
  have hs := congrArg (fun x : ZMod p => 2 * x) hc.2.1
  rw [he, Nat.mul_div_assoc _ ht, Nat.cast_mul, Nat.cast_ofNat]
  simpa [mul_add] using hs

end Spm.Em
