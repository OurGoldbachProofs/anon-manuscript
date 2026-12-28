import Mathlib.RingTheory.ZMod.UnitsCyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem dyadic_power (n : ℕ) (hn : 4 ≤ n) :
    ∃ k : ℕ, (5 : ZMod (2^n)) ^ k = 113 ∧ 4 ∣ k := by
  let u : (ZMod (2^n))ˣ := ZMod.unitOfCoprime 113 (by
    apply Nat.Coprime.pow_right
    decide)
  have hu : u ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2^n))ˣ) ⊔ Subgroup.zpowers (-1) := by
    rw [(ZMod.isComplement'_zpowers_unitFive_neg_one n).sup_eq_top]
    exact Subgroup.mem_top _
  obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup.mp hu
  obtain ⟨k,hk⟩ := ((isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers).mpr ha
  obtain ⟨j,hj⟩ := ((isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers).mpr hb
  change (ZMod.unitFive : (ZMod (2^n))ˣ) ^ k = a at hk
  change (-1 : (ZMod (2^n))ˣ) ^ j = b at hj
  rw [← hk,← hj] at he
  have e : (5 : ZMod (2^n))^k = 113 := by
    rcases neg_one_pow_eq_or (ZMod (2^n))ˣ j with pos|neg
    · rw [pos,mul_one] at he
      have h := congrArg Units.val he
      rw [Units.val_pow_eq_pow_val,ZMod.coe_unitFive] at h
      exact h
    · rw [neg,mul_neg_one] at he
      have h := congrArg Units.val he
      rw [Units.val_neg, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] at h
      change -(5:ZMod (2^n))^k = 113 at h
      let π := ZMod.castHom (show 4 ∣ 2^n from pow_dvd_pow 2 (by omega : 2 ≤ n)) (ZMod 4)
      have h' := congrArg π h
      rw [map_neg,map_pow,map_ofNat,map_ofNat,show (5:ZMod 4) = 1 by decide,one_pow] at h'
      exact (by decide : (-1 : ZMod 4) ≠ 113) h' |>.elim
  refine ⟨k,e,?_⟩
  let π := ZMod.castHom (show 16 ∣ 2^n from pow_dvd_pow 2 hn) (ZMod 16)
  have h := congrArg π e
  rw [map_pow,map_ofNat,map_ofNat,show (113:ZMod 16) = 1 by decide] at h
  have he₄ : orderOf (5 : ZMod 16) = 4 := ZMod.orderOf_five 2
  rw [← he₄]
  exact orderOf_dvd_of_pow_eq_one h

theorem exponent_for_rotor {c : ℕ} (hc : 3 ≤ c) :
    ∃ k : ℕ, (5 : ZMod (4^c))^k = 113 ∧ 4 ∣ k := by
  rw [show (4:ℕ)^c = 2^(2*c) by rw [pow_mul]; rfl]
  exact dyadic_power _ (by omega)

end BostonMarkinMinimalRamificationLifting

end
