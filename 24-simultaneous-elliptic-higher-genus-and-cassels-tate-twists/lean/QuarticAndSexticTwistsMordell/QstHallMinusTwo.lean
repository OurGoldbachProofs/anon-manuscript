module

public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- Lift a norm representation along one step of integer descent.
The factor c + d√(-2) has norm s and c ≡ rd mod s. -/
theorem hallLiftNorm {x s r c d : ℤ} (hs : 0 < s) (hr : r ^ 2 + 2 = x * s)
    (hc : c ^ 2 + 2 * d ^ 2 = s) (hd : s ∣ c - d * r) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = x ∧ x ∣ a - b * r := by
  obtain ⟨b, hb⟩ := hd
  have hc' : c = d * r + s * b := by linarith
  rw [hc'] at hc
  have hunit : x * d ^ 2 + 2 * r * d * b + s * b ^ 2 = 1 := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination hc - d ^ 2 * hr
  refine ⟨r * b + x * d, b, ?_, d, by ring⟩
  linear_combination x * hunit + b ^ 2 * hr

/-- A positive divisor x of y² + 2 has a representation by the norm
form a² + 2b² compatible with y modulo x. -/
theorem hallNormFactor (x : ℤ) (hx : 0 < x) (y : ℤ) (hd : x ∣ y ^ 2 + 2) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = x ∧ x ∣ a - b * y := by
  induction x using Int.strongRec (m := 2) generalizing y with
  | lt x h =>
    have he : x = 1 := by omega
    subst x
    exact ⟨1, 0, by decide, one_dvd _⟩
  | ge x h ih =>
    let r := y % x
    have hr0 : 0 ≤ r := Int.emod_nonneg y hx.ne'
    have hrx : r < x := Int.emod_lt_of_pos y hx
    have he : y = r + x * (y / x) := (Int.emod_add_mul_ediv y x).symm
    have hs : x ∣ r ^ 2 + 2 := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨q - (y / x) * (y + r), ?_⟩
      linear_combination hq - (y + r) * he
    obtain ⟨s, hs⟩ := hs
    have hs0 : 0 < s := by
      by_contra! hsn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hsn]
    have hsx : s < x := by
      apply lt_of_mul_lt_mul_left _ hx.le
      rw [← hs]
      nlinarith [mul_nonneg (show 0 ≤ x - 1 - r by omega) (show 0 ≤ x - 1 + r by omega)]
    obtain ⟨c, d, hc, hcd⟩ := ih s hsx hs0 r ⟨x, by rw [hs, mul_comm]⟩
    obtain ⟨a, b, ha, q, hq⟩ := hallLiftNorm hs0 hs hc hcd
    refine ⟨a, b, ha, q - b * (y / x), ?_⟩
    linear_combination hq - b * he

theorem hallEqualNorm {u v y : ℤ} (h : u ^ 2 + 2 * v ^ 2 = y ^ 2 + 2)
    (hd : y ^ 2 + 2 ∣ u - v * y) : v ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := hd
  have hu : u = v * y + (y ^ 2 + 2) * z := by linarith
  rw [hu] at h
  have he : (v + y * z) ^ 2 + 2 * z ^ 2 = 1 := by
    apply mul_left_cancel₀ (show y ^ 2 + 2 ≠ 0 by nlinarith)
    linear_combination h
  have hz0 : z = 0 := by
    by_contra hne
    have hsq : 1 ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
    nlinarith [sq_nonneg (v + y * z)]
  simpa [hz0] using he

theorem hallCubeNorm {a b x y : ℤ} (hxy : y ^ 2 + 2 = x ^ 3)
    (hn : a ^ 2 + 2 * b ^ 2 = x) (hd : x ∣ a - b * y) :
    (b * (3 * a ^ 2 - 2 * b ^ 2)) ^ 2 = 1 := by
  apply hallEqualNorm (u := a ^ 3 - 6 * a * b ^ 2) (y := y)
  · rw [hxy, ← hn]
    ring
  obtain ⟨t, ht⟩ := hd
  refine ⟨t ^ 3 - 3 * a * b ^ 2 + y * b ^ 3, ?_⟩
  have hpow : (a - b * y) ^ 3 = (y ^ 2 + 2) * t ^ 3 := by rw [ht, mul_pow, hxy]
  linear_combination hpow

/-- No bound on either coordinate is used. -/
theorem hallMinusTwo (x y : ℤ) :
    y ^ 2 = x ^ 3 + (-2) ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  constructor
  · intro h
    have hxy : y ^ 2 + 2 = x ^ 3 := by linarith
    have hx : 0 < x := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg x)]
    obtain ⟨a, b, hn, hd⟩ := hallNormFactor x hx y (by rw [hxy]; exact dvd_pow_self _ (by decide))
    have hc := hallCubeNorm hxy hn hd
    rw [mul_pow] at hc
    have hb : b ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hc with hb | hb
      · exact hb
      · nlinarith
    rw [hb] at hc hn
    have ha : a ^ 2 = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (3 * a ^ 2 - 2 * 1) ^ 2 = 1 ^ 2 by
        simpa using hc) with ha | ha <;> omega
    have he : x = 3 := by omega
    refine ⟨he, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [h, he]
    decide
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

end QuarticAndSexticTwistsMordell

