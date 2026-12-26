import GraphMatroidUltimateCore.FrequencyExpansion

namespace GraphMatroidUltimate

open Finset Equiv

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem frequencyPair_card : Fintype.card (FrequencyPair p) = p.factorial^2 := by
  unfold FrequencyPair
  rw [Fintype.card_prod, Fintype.card_perm, ZMod.card, sq]

theorem frequencyLinear (g : K → ℤ) :
    ∑ x : FrequencyPair p, ∑ i, g (frequencyWord x i) =
      (p.factorial : ℤ)^2 * ∑ u, g u := by
  let f := fun x : FrequencyPair p => ∑ i, g (frequencyWord x i)
  have e (t : K) : (∑ x : FrequencyPair p, ∑ i, g (frequencyWord x i + t)) = ∑ x, f x := by
    let s : Perm (FrequencyPair p) :=
      Equiv.prodCongr (Equiv.mulLeft (Equiv.addRight 0)) (Equiv.mulLeft (Equiv.addRight (0+t)))
    refine Fintype.sum_equiv s _ _ fun x => ?_
    change _ = f (frequencyTranslate (0,t) x)
    simp only [f, frequencyTranslate_word]
  have h := sum_congr (rfl : (univ : Finset K) = univ) (fun t _ => e t)
  rw [sum_comm, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  have hr (x : FrequencyPair p) :
      (∑ t, ∑ i, g (frequencyWord x i+t)) = p * ∑ u, g u := by
    rw [sum_comm]
    have hi (i : K) : (∑ t, g (frequencyWord x i+t)) = ∑ u, g u :=
      Equiv.sum_comp (Equiv.addLeft (frequencyWord x i)) g
    simp only [hi, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  simp only [hr, sum_const, card_univ, frequencyPair_card, nsmul_eq_mul, Nat.cast_pow] at h
  apply mul_left_cancel₀ (Int.natCast_pos.mpr (Fact.out : p.Prime).pos).ne'
  change (p : ℤ) * (∑ x, f x) = _
  rw [← h]
  ring

/-- First variation to four powers of the prime, for an arbitrary perturbation. -/
theorem frequencyFourth (hp : 3 ≤ p) (a : ℤ) (g : K → ℤ) :
    (p : ℤ)^4 ∣ frequencySum (fun t => p*g t + a) -
      (p.factorial : ℤ)^2 * (a^p + p*a^(p-1)*(∑ t, g t)) := by
  have he := frequencyError_sum hp a g
  unfold frequencyError at he
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, frequencyPair_card, nsmul_eq_mul,
    Nat.cast_pow, ← Finset.mul_sum, frequencyLinear] at he
  unfold frequencySum
  convert he using 1
  ring

theorem frequencyFactorial (p : ℕ) [Fact p.Prime] :
    (p.factorial : ℤ) = p * ((p-1).factorial : ℤ) := by
  have h := Nat.factorial_succ (p-1)
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h
  rw [h, Nat.cast_mul]

/-- The split and nonsplit profiles share the same signed formula. -/
theorem frequencySignedDigit (hp : 3 ≤ p) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (t₀ : K) :
    (p : ℤ)^4 ∣ frequencySum (fun t => p-ε + if t = t₀ then p*ε else 0) -
      (-ε * (p.factorial : ℤ)^2 + ε*p^3*((p-1).factorial : ℤ)^2) := by
  let g (t : K) : ℤ := 1 + if t = t₀ then ε else 0
  have hg : ∑ t, g t = p + ε := by
    simp [g, sum_add_distrib, ZMod.card]
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ep : (-ε)^p = -ε ∧ (-ε)^(p-1) = 1 := by
    rcases he with rfl | rfl
    · exact ⟨ho.neg_one_pow, (Nat.Odd.sub_odd ho odd_one).neg_one_pow⟩
    · simp
  have hz : (fun t => (p : ℤ)*g t + -ε) =
      fun t => (p : ℤ)-ε + if t = t₀ then p*ε else 0 := by
    funext t
    unfold g
    split <;> ring
  have h := frequencyFourth hp (-ε) g
  rw [hz, hg, ep.1, ep.2, frequencyFactorial] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m + ((p-1).factorial : ℤ)^2, ?_⟩
  rw [frequencyFactorial, sub_eq_iff_eq_add.mp hm]
  ring

end GraphMatroidUltimate
