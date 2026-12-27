module
public import QuarticAndSexticTwistsMordell.QstCubicSigns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- For cube-free n the prime three enters the scaling only when 9 divides n. -/
def cubicFactor (n : ℕ) : ℤ :=
  (if 2 ∣ n then 2 else 1) * (if 9 ∣ n then 3 else 1)

def cubicK (n : ℕ) : ℤ := -432 * (n : ℤ) ^ 2 / cubicFactor n ^ 6

lemma cubic_dvd (n : ℕ) : cubicFactor n ^ 6 ∣ -432 * (n : ℤ) ^ 2 := by
  unfold cubicFactor
  split
  · rename_i h₂
    split
    · rename_i h₉
      obtain ⟨m, hm⟩ := (show 18 ∣ n by omega)
      refine ⟨-3 * (m : ℤ) ^ 2, ?_⟩
      rw [hm]
      push_cast
      ring
    · obtain ⟨m, hm⟩ := h₂
      refine ⟨-27 * (m : ℤ) ^ 2, ?_⟩
      rw [hm]
      push_cast
      ring
  · split
    · rename_i h₉
      obtain ⟨m, hm⟩ := h₉
      refine ⟨-48 * (m : ℤ) ^ 2, ?_⟩
      rw [hm]
      push_cast
      ring
    · simp

lemma cubic_normalize (n : ℕ) : cubicK n * cubicFactor n ^ 6 = -432 * (n : ℤ) ^ 2 :=
  Int.ediv_mul_cancel (cubic_dvd n)

theorem cubic_free {n : ℕ} (hn : PowerFree 3 n) : PowerFree 6 (cubicK n) := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  obtain ⟨hk, hd⟩ := cubic_scale_nonzero hn' (cubic_normalize n)
  refine ⟨hk.ne, fun p hp h => ?_⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hk.ne)] at h
  have hv := cubic_scale_val hn' (cubic_normalize n) p
  rw [cubic_v432] at hv
  have hm := cubic_n_lt hn hp
  by_cases h₂ : p = 2
  · subst p
    rw [ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 3)] at hv
    have hh := Nat.prime_two.dvd_iff_one_le_factorization hn'
    have h₂ : 2 ∣ n := by omega
    have hd₂ : 2 ∣ (cubicFactor n).natAbs := by
      rw [cubicFactor, ite_eq_left h₂, Int.natAbs_mul]
      exact dvd_mul_right 2 _
    have h' := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hd)).mp hd₂
    omega
  by_cases h₃ : p = 3
  · subst p
    rw [ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_left rfl] at hv
    have hh : 9 ∣ n ↔ 2 ≤ n.factorization 3 :=
      Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn'
    have h₉ : 9 ∣ n := by omega
    have hd₃ : 3 ∣ (cubicFactor n).natAbs := by
      rw [cubicFactor, ite_eq_left h₉, Int.natAbs_mul]
      exact dvd_mul_left 3 _
    have h' := (Nat.prime_three.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hd)).mp hd₃
    omega
  rw [ite_eq_right h₂, ite_eq_right h₃] at hv
  omega

/-- No normalization input is needed for the explicit cube-free slice. -/
theorem cubic_normalized_bridge {n : ℕ} (hn : PowerFree 3 n) :
    PowerFree 6 (cubicK n) ∧
    sIso (cubicK n) (if n = 1 then 3 else if n = 2 then 2 else 1) ∧
    sexticSign (cubicK n) = cubicSign n :=
  ⟨cubic_free hn, cubic_bridge hn (cubic_normalize n) (cubic_free hn)⟩

end QuarticAndSexticTwistsMordell

