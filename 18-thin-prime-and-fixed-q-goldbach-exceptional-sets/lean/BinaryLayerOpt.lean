import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BinaryLayerOpt

/-- Each rough composite pays at least its least prime divisor. -/
theorem pay_small_prime (n z : ℕ) (hn : 1 < n) (hc : ¬ n.Prime)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    ∃ p m : ℕ, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ n = p*m ∧
      ∀ q : ℕ, q.Prime → q ∣ m → z ≤ q := by
  have hp := Nat.minFac_prime (show n ≠ 1 by lia)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hpos : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm; lia
  have hne : m ≠ 1 := fun h => hc (by rw [hm, h, mul_one]; exact hp)
  have hle := Nat.minFac_le_of_dvd (show 2 ≤ m by lia)
    (show m ∣ n by exact ⟨n.minFac, by rw [mul_comm m]; exact hm⟩)
  refine ⟨n.minFac, m, hp, hr _ hp (Nat.minFac_dvd n), hle, hm, ?_⟩
  intro q hq hd
  apply hr _ hq
  rw [hm]
  exact dvd_mul_of_dvd_right hd _

theorem signed_minorant (n z : ℕ) (s : Finset ℕ) (hn : 1 < n)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p)
    (hs : ∀ p m : ℕ, p.Prime → z ≤ p → p ≤ m → n = p*m →
       (∀ q : ℕ, q.Prime → q ∣ m → z ≤ q) → p ∈ s) :
    1 - (s.card : ℤ) ≤ if n.Prime then 1 else 0 := by
  split
  · lia
  · rename_i hc
    obtain ⟨p,m,hp,hz,hle,hm,h⟩ := pay_small_prime n z hn hc hr
    have : 0 < s.card := Finset.card_pos.mpr ⟨p,hs p m hp hz hle hm h⟩
    lia

/-- One triple with a large prime has a smaller charge. -/
theorem triple_charge (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ht : x+y+z=1) (hl : 1/2 < z) :
    (if x ≤ 1/2 then (1:ℕ) else 0) + (if y ≤ 1/2 then 1 else 0) +
    (if z ≤ 1/2 then 1 else 0) = 2 := by
  rw [ite_eq_left (show x ≤ 1/2 by linarith), ite_eq_left (show y ≤ 1/2 by linarith), ite_eq_right (not_le.mpr hl)]

theorem moment_to_proportion (U H p c : ℝ) 
    (hU : c^24 ≤ U^24) (hp : 0 ≤ p) (hs : U^24 ≤ p^23 * H)
    (hH : H * (1417/10^12 : ℝ)^23 < c^24) (hn : 0 ≤ H) :
    1417/10^12 < p := by
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h 23) hn
  exact (not_lt.mpr (hU.trans (hs.trans (h1.trans (le_of_eq (mul_comm _ _)))))) hH

/-- Affine transfer of the negative correlation to the model. -/
theorem model_deficit {ι : Type*} (s : Finset ι) (a t g : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, a i * t i ≤ 0) (hx : x ≤ ∑ i ∈ s, a i * g i) :
    ∑ i ∈ s, a i * (t i - g i) ≤ -x := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [Finset.sum_nonpos h]

theorem short_range (r : ℚ) (lo : 1/1000 ≤ r) (hi : r ≤ 19/100) :
    ∃ u ∈ ([(7039,32186),(23459,90150),(60993,197887),(140753,382059),
      (281505,639166),(492633,939503),(762408,1234245),(1032183,1464327),
      (1278499,1631271),(1477898,1741857),(1642109,1818836),(1747673,1862231),
      (1829778,1892940),(1876696,1909323)] : List (ℚ × ℚ)),
      u.1 + 500 ≤ 10^7*r ∧ 10^7*r + 500 ≤ u.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  generalize hx : (10:ℚ)^7*r = x
  have l : 10000 ≤ x := by linarith
  have h : x ≤ 1900000 := by linarith
  clear lo hi hx r
  simp only [or_and_right, exists_or, exists_eq_left]
  grind

end BinaryLayerOpt
#print axioms BinaryLayerOpt.pay_small_prime
#print axioms BinaryLayerOpt.signed_minorant
#print axioms BinaryLayerOpt.triple_charge
#print axioms BinaryLayerOpt.moment_to_proportion
#print axioms BinaryLayerOpt.model_deficit
#print axioms BinaryLayerOpt.short_range
