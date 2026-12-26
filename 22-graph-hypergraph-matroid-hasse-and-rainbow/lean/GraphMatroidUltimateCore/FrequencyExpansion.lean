import GraphMatroidUltimateCore.FrequencyWeights
import Mathlib.Data.Nat.Choose.Dvd

/-!
Integral first variation: the product error is quadratic, and gains a third
power when all entries are equal and the number of entries is the prime.
-/

namespace GraphMatroidUltimate

open Finset Equiv

theorem frequencyProduct_error {I : Type*} (p a : ℤ) (g : I → ℤ) (s : Finset I) :
    p^2 ∣ (∏ i ∈ s, (p*g i + a)) - a^s.card - p*a^(s.card-1)*(∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases h : s.card = 0
    · rw [card_eq_zero.mp h]
      simp
    obtain ⟨m, hm⟩ := ih
    have hp : a*a^(s.card-1) = a^s.card := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    have he : (∏ j ∈ s, (p*g j + a)) =
        p^2*m + p*a^(s.card-1)*(∑ j ∈ s, g j) + a^s.card := by
      rw [← hm]
      ring
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.add_sub_cancel, he, pow_succ a s.card]
    refine ⟨(p*g i + a)*m + g i*a^(s.card-1)*(∑ j ∈ s, g j), ?_⟩
    rw [← hp]
    ring

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem frequencyPower_error (hp : 3 ≤ p) (a b : ℤ) :
    (p : ℤ)^3 ∣ (p*b+a)^p - a^p - p*a^(p-1)*(p*b) := by
  let f (k : ℕ) := ((p : ℤ)*b)^k * a^(p-k) * (p.choose k : ℤ)
  have he : ((p : ℤ)*b+a)^p = (∑ k ∈ range (p-1), f (k+2)) + f 1 + a^p := by
    rw [add_pow]
    change (∑ k ∈ range (p+1), f k) = _
    rw [sum_range_succ']
    have hs := sum_range_succ' (fun j => f (j+1)) (p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hs
    rw [hs]
    simp [f]
  have h1 : f 1 = p*a^(p-1)*(p*b) := by
    simp [f]
    ring
  rw [he, h1, add_sub_cancel_right, add_sub_cancel_right]
  apply dvd_sum
  intro k _
  cases k with
  | zero =>
    have hd : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
      Int.ofNat_dvd.mpr ((Fact.out : p.Prime).dvd_choose_self (by decide) hp)
    obtain ⟨m, hm⟩ := hd
    change (p : ℤ)^3 ∣ ((p : ℤ)*b)^2 * a^(p-2) * (p.choose 2 : ℤ)
    rw [hm]
    exact ⟨b^2*a^(p-2)*m, by ring⟩
  | succ k =>
    unfold f
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_trans (pow_dvd_pow (p : ℤ) (show 3 ≤ k.succ+2 by omega))
      (pow_dvd_pow_of_dvd (dvd_mul_right (p : ℤ) b) _)

def frequencyError (a : ℤ) (g : K → ℤ) (z : K → K) : ℤ :=
  (∏ i, (p*g (z i) + a)) - a^p - p*a^(p-1)*(∑ i, g (z i))

theorem frequencyError_sum (hp : 3 ≤ p) (a : ℤ) (g : K → ℤ) :
    (p : ℤ)^4 ∣ ∑ x : FrequencyPair p, frequencyError a g (frequencyWord x) := by
  apply frequencyCriterion
  · intro z t
    unfold frequencyError
    have he : (∏ i, ((p : ℤ)*g (z (i+t)) + a)) = ∏ i, ((p : ℤ)*g (z i) + a) :=
      Equiv.prod_comp (Equiv.addRight t) (fun i => (p : ℤ)*g (z i) + a)
    have hs : (∑ i, g (z (i+t))) = ∑ i, g (z i) :=
      Equiv.sum_comp (Equiv.addRight t) (fun i => g (z i))
    rw [he, hs]
  · rw [show (p : ℤ)^4 = p*p^3 by ring]
    refine mul_dvd_mul (dvd_refl _) (dvd_sum ?_)
    intro t _
    simp only [frequencyError, prod_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact frequencyPower_error hp a (g t)
  · intro z
    rw [show (p : ℤ)^4 = p^2*p^2 by ring]
    refine mul_dvd_mul (dvd_refl _) ?_
    simpa only [frequencyError, card_univ, ZMod.card] using frequencyProduct_error p a (fun i => g (z i)) univ

end GraphMatroidUltimate
