module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell



/-- The maximal order has basis 1, β with β² = β − 2. -/
def m7Norm (a b : ℤ) := a ^ 2 + a * b + 2 * b ^ 2

lemma m7Lift {x s r c d : ℤ} (hs : 0 < s) (hr : r ^ 2 + r + 2 = x * s)
    (hc : m7Norm c d = s) (hd : s ∣ c - d * r) :
    ∃ a b : ℤ, m7Norm a b = x ∧ x ∣ a - b * r := by
  obtain ⟨b, hb⟩ := hd
  unfold m7Norm at hc ⊢
  have hc' : c = d * r + s * b := by linarith
  rw [hc'] at hc
  have hunit : x * d ^ 2 + (2 * r + 1) * d * b + s * b ^ 2 = 1 := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination hc - d ^ 2 * hr
  refine ⟨r * b + x * d, b, ?_, d, by ring⟩
  linear_combination x * hunit + b ^ 2 * hr

lemma m7Factor (x : ℤ) (hx : 0 < x) (y : ℤ) (hd : x ∣ y ^ 2 + y + 2) :
    ∃ a b : ℤ, m7Norm a b = x ∧ x ∣ a - b * y := by
  induction x using Int.strongRec (m := 2) generalizing y with
  | lt x h =>
    have he : x = 1 := by omega
    subst x
    exact ⟨1, 0, by decide, one_dvd _⟩
  | ge x h ih =>
    let u := y % x
    have hu0 : 0 ≤ u := Int.emod_nonneg y hx.ne'
    have hux : u < x := Int.emod_lt_of_pos y hx
    obtain ⟨r, k, he, hl, hu⟩ : ∃ r k : ℤ, y = r + x * k ∧ -x ≤ 2 * r + 1 ∧ 2 * r + 1 ≤ x := by
      have he : y = u + x * (y / x) := (Int.emod_add_mul_ediv y x).symm
      by_cases hv : 2 * u + 1 ≤ x
      · exact ⟨u, y / x, he, by omega, hv⟩
      · exact ⟨u - x, y / x + 1, by linarith, by omega, by omega⟩
    have hs : x ∣ r ^ 2 + r + 2 := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨q - k * (y + r + 1), ?_⟩
      linear_combination hq - (y + r + 1) * he
    obtain ⟨s, hs⟩ := hs
    have hs0 : 0 < s := by
      by_contra! hsn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hsn, sq_nonneg (2 * r + 1)]
    have hsx : s < x := by
      apply lt_of_mul_lt_mul_left _ hx.le
      rw [← hs]
      nlinarith [mul_nonneg (show 0 ≤ x - (2 * r + 1) by omega)
        (show 0 ≤ x + (2 * r + 1) by omega)]
    obtain ⟨c, d, hc, hcd⟩ := ih s hsx hs0 r ⟨x, by rw [hs, mul_comm]⟩
    obtain ⟨a, b, ha, q, hq⟩ := m7Lift hs0 hs hc hcd
    refine ⟨a, b, ha, q - b * k, ?_⟩
    linear_combination hq - b * he

lemma m7Unit {t d u v y : ℤ} (hdisc : 7 ≤ 4 * d - t ^ 2)
    (h : u ^ 2 + t * u * v + d * v ^ 2 = y ^ 2 + t * y + d)
    (hd : y ^ 2 + t * y + d ∣ u - v * y) : v ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := hd
  have hu : u = v * y + (y ^ 2 + t * y + d) * z := by linarith
  rw [hu] at h
  have he : (2 * v + (2 * y + t) * z) ^ 2 + (4 * d - t ^ 2) * z ^ 2 = 4 := by
    apply mul_left_cancel₀ (show y ^ 2 + t * y + d ≠ 0 by nlinarith [sq_nonneg (2 * y + t)])
    linear_combination 4 * h
  have hz0 : z = 0 := by
    by_contra hne
    have hsq : 1 ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
    nlinarith [sq_nonneg (2 * v + (2 * y + t) * z),
      mul_le_mul_of_nonneg_right hdisc (sq_nonneg z)]
  rw [hz0] at he
  linarith

lemma m7OddImpossible {x y : ℤ} (hxy : y ^ 2 + 7 = x ^ 3) (hx : 0 < x) (hodd : Odd x) :
    False := by
  have hev : Even y := by
    have ho : Odd (y ^ 2 + 7) := hxy.symm ▸ hodd.pow
    rw [Int.odd_iff] at ho
    apply (Int.even_pow' (n := 2) (by decide)).mp
    rw [Int.even_iff]
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℤ, y - 1 + x = 2 * r := by
    rw [Int.even_iff] at hev
    rw [Int.odd_iff] at hodd
    exact ⟨(y - 1 + x) / 2, by omega⟩
  have hd : x ∣ r ^ 2 + r + 2 := by
    apply (hodd.isCoprime_two.pow_right (n := 2)).dvd_of_dvd_mul_left
    refine ⟨x ^ 2 + 2 * y + x, ?_⟩
    linear_combination hxy - (2 * r + 1 + y + x) * hr
  obtain ⟨a, b, hn, q, hq⟩ := m7Factor x hx r hd
  have hb : Even b := by
    have hv : Odd (a * (a + b)) := by
      have hp : a * (a + b) = x - 2 * b ^ 2 := by unfold m7Norm at hn; linarith
      rw [hp, Int.odd_iff]
      rw [Int.odd_iff] at hodd
      omega
    rw [Int.odd_mul, Int.odd_iff, Int.odd_iff] at hv
    rw [Int.even_iff]
    omega
  obtain ⟨c, rfl⟩ := even_iff_two_dvd.mp hb
  let A := a + c
  have hA : A ^ 2 + 7 * c ^ 2 = x := by
    unfold m7Norm at hn
    unfold A
    linarith
  have hB : A - c * y = x * (q + c) := by
    unfold A
    linear_combination hq - c * hr
  have hv : (c * (3 * A ^ 2 - 7 * c ^ 2)) ^ 2 = 1 := by
    apply m7Unit (t := 0) (d := 7) (y := y) (u := A ^ 3 - 21 * A * c ^ 2) (by decide)
    · simp only [zero_mul, add_zero]; rw [hxy, ← hA]; ring
    refine ⟨(q + c) ^ 3 - 3 * A * c ^ 2 + y * c ^ 3, ?_⟩
    have hpow : (A - c * y) ^ 3 = (y ^ 2 + 7) * (q + c) ^ 3 := by rw [hB, mul_pow, hxy]
    linear_combination hpow
  rw [mul_pow] at hv
  have hc : c ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hv with h1 | h1
    · exact h1
    · nlinarith
  rw [hc, one_mul, sq_eq_one_iff] at hv
  rcases hv with h1 | h1
  · omega
  · have h2 : A ^ 2 = 2 := by omega
    rcases lt_or_ge A 0 with hneg | hpos
    · have h3 : A ≤ -2 ∨ A = -1 := by omega
      rcases h3 with h3 | h3 <;> nlinarith
    · have h3 : 2 ≤ A ∨ A = 1 ∨ A = 0 := by omega
      rcases h3 with h3 | h3 | h3 <;> nlinarith

end QuarticAndSexticTwistsMordell
