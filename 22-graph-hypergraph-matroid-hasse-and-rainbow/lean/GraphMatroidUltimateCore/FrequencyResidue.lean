import GraphMatroidUltimateCore.FrequencyStabilizers
import GraphMatroidUltimateCore.FrequencyCorrection

namespace GraphMatroidUltimate

open Finset Equiv Function
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem frequencyAffine_sum (n : K → ℤ) :
    (∑ x : FrequencyPair p with x ∈ Set.range frequencyAffinePair, ∏ i, n (frequencyWord x i)) =
      ((p : ℤ) - 2) * p * ∑ t, (n t)^p := by
  have he : (univ.filter fun x : FrequencyPair p => x ∈ Set.range frequencyAffinePair) =
      univ.image frequencyAffinePair := by
    ext x
    simp [Set.mem_range]
  rw [he, sum_image frequencyAffine_injective.injOn]
  rw [Fintype.sum_prod_type]
  simp only [frequencyAffine_word, prod_const, card_univ, ZMod.card, Fintype.sum_prod_type,
    sum_const, frequencySlopes_card, nsmul_eq_mul]
  rw [Nat.cast_sub (Fact.out : p.Prime).two_le, Nat.cast_ofNat, mul_assoc]

theorem frequencyNonaffine_sum (n : K → ℤ) :
    (p : ℤ)^2 ∣ ∑ x : FrequencyPair p with x ∉ Set.range frequencyAffinePair,
      ∏ i, n (frequencyWord x i) := by
  refine frequencyPackets (G := K × K) (X := FrequencyPair p) _
    frequencyRotate frequencyRotate_unit frequencyRotate_comp ?_
    (fun x hx => frequencyAffine_free x (mem_filter.mp hx).2) _ _ ?_
  · intro x hx a
    refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hx).2 ?_⟩
    have back := frequencyAffine_closed (-a) _ h
    rw [frequencyRotate_comp, neg_add_cancel, frequencyRotate_unit] at back
    exact back
  · intro x _
    have e (a : K × K) : (∏ i, n (frequencyWord (frequencyRotate a x) i)) =
        ∏ i, n (frequencyWord x i) := by
      simp_rw [frequencyRotate_word]
      exact Equiv.prod_comp (Equiv.addRight a.1) (fun i => n (frequencyWord x i))
    simp_rw [e]
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, ← sq]
    exact dvd_mul_right _ _

/-- The first nonconstant digit is determined by the mass alone. -/
theorem frequencyResidue (n : K → ℤ) :
    (p : ℤ)^2 ∣ frequencySum n + 2*p*(∑ t, n t) := by
  have hz : (p : ℤ) ∣ (∑ t, (n t)^p) - ∑ t, n t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨b, hb⟩ := hz
  obtain ⟨m, hm⟩ := frequencyNonaffine_sum n
  rw [frequencySum, ← sum_filter_add_sum_filter_not _ (fun x => x ∈ Set.range frequencyAffinePair),
    frequencyAffine_sum n, hm, sub_eq_iff_eq_add.mp hb]
  exact ⟨m + (p-2)*b + ∑ t, n t, by ring⟩

theorem frequencyPoint_residue :
    (p : ℤ)^2 ∣ frequencySum (frequencyDelta (p := p)) + 2*p := by
  have h := frequencyResidue (frequencyDelta (p := p))
  rw [show ∑ t : K, frequencyDelta t = 1 from frequencyI_eq 0, mul_one] at h
  exact h

theorem frequencyPoint_digit (q : K × K → K) :
    (p : ℤ)^5 ∣ (p : ℤ) * (∑ u : K × K, frequencySum (frequencyHist q (fun y => y = u))) +
      2*p^4 := by
  simp only [frequencySingleton, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul]
  obtain ⟨m, h⟩ := frequencyPoint_residue (p := p)
  rw [eq_sub_iff_add_eq.mpr h]
  exact ⟨m, by ring⟩

end GraphMatroidUltimate
