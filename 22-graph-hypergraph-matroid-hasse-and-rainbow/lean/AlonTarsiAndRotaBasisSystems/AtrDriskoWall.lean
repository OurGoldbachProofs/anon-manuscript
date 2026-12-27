import AlonTarsiAndRotaBasisSystems.AtrDrisko

/-!
# The first-residue obstruction on arbitrary supports

In characteristic `p` one may drop `p - 1` factors of a determinant
whenever at least `p` are present. A row of full degree then has too few
remaining slots. This argument also applies after two symbols are pinned.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m n p : ℕ}

theorem covers_shift [Fact (Nat.Prime p)] (k : ℕ) (T : Fin n → Finset (Fin n)) :
    (coversSum (k + p) T : ZMod p) = (coversSum (k + 1) T : ZMod p) := by
  rw [coversSum_cast, coversSum_cast]
  simp_rw [pow_add, ZMod.pow_card, pow_one]

theorem covers_divisible (hp : p.Prime) (h : p ≤ m)
    (T : Fin n → Finset (Fin n)) (i : Fin n) (hi : (T i).card = m) :
    (p : ℤ) ∣ coversSum m T := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, ← Nat.sub_add_cancel h, covers_shift]
  have hh : m - p + 1 < (T i).card := by
    rw [hi]
    have := hp.one_lt
    lia
  rw [coversSum_zero _ i hh, Int.cast_zero]

/-- In particular the upper shift still vanishes after the two exact normalizations. -/
theorem pinned_divisible (hp : p.Prime) (h : p ≤ m) : (p : ℤ) ∣ pinned m := by
  rw [pinned, pin]
  refine Finset.dvd_sum fun σ _ => ?_
  by_cases he : σ 0 = 1
  · rw [ite_eq_left he, pair]
    refine dvd_mul_of_dvd_right (covers_divisible hp h _ 0 ?_) _
    rw [holes, he]
    exact remaining_card one_ne_zero
  · rw [ite_eq_right he]
    exact dvd_zero _

theorem coefficient_divisible (hp : p.Prime) (h : p ≤ n) :
    (p : ℤ) ∣ Atr.Glynn.coefficient n := by
  let T : Fin n → Finset (Fin n) := fun _ => Finset.univ
  have he : coversSum n T = Atr.Glynn.coefficient n := by
    classical
    unfold coversSum Atr.Glynn.coefficient
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hh (i : Fin n) : Covers (T i) (fun j => σ j i) ↔
        Function.Bijective (fun j => σ j i) := by
      rw [← Finite.surjective_iff_bijective]
      simp [Function.Surjective, Covers, T]
    simp only [hh]
  rw [← he]
  exact covers_divisible hp h T ⟨0, hp.pos.trans_le h⟩ (by simp [T])

theorem power_both {a : ℕ} (hp : p.Prime) (ha : 1 < a) :
    (p : ℤ) ∣ Atr.Glynn.coefficient (p ^ a - 1) ∧ (p : ℤ) ∣ pinned (p ^ a - 1) := by
  have hlt : p < p ^ a := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt ha
  have h : p ≤ p ^ a - 1 := by lia
  exact ⟨coefficient_divisible hp h, pinned_divisible hp h⟩

theorem extra_factor (hp : p.Prime) (h : p ≤ m) (hm : Even m) :
    ((m + 2).factorial : ℤ) * (((m + 1 : ℕ) : ℤ) * (p : ℤ)) ∣
      Atr.Glynn.coefficient (m + 2) := by
  rw [pinned_factor hm]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (pinned_divisible hp h))

theorem order_twenty_six :
    (3 : ℤ) ∣ Atr.Glynn.coefficient 26 ∧ (5 : ℤ) ∣ pinned 24 :=
  ⟨(power_both (p := 3) (a := 3) (by decide) (by decide)).1,
    (power_both (p := 5) (a := 2) (by decide) (by decide)).2⟩

theorem order_thirty_four :
    (5 : ℤ) ∣ Atr.Glynn.coefficient 34 ∧ (11 : ℤ) ∣ pinned 32 :=
  ⟨coefficient_divisible (by decide) (by decide), pinned_divisible (by decide) (by decide)⟩

end

end Atr.Drisko
