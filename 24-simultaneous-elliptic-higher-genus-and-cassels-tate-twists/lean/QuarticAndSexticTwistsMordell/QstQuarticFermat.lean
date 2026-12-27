module

public import QuarticAndSexticTwistsMordell.QstQuarticIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

lemma qFermatRational {u v : ℚ} (hu : u ≠ 0) : u ^ 4 + 1 ≠ v ^ 2 := by
  intro h
  have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hn : u.num ≠ 0 := by simpa using hu
  have he : (v * (u.den : ℚ) ^ 2) ^ 2 = ((u.num ^ 4 + (u.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [mul_pow, ← h]
    have h0 := (div_eq_iff hd).mp u.num_div_den
    rw [h0]
    ring
  obtain ⟨z, hz⟩ := qIntegralSq he
  rw [← hz, eq_comm] at he
  exact not_fermat_42 (c := z) hn (by exact_mod_cast u.den_ne_zero : (u.den : ℤ) ≠ 0)
    (by exact_mod_cast he)

lemma qMinusOneAffine {x y : ℚ} (h : (qCurve (-1)).Nonsingular x y) : y = 0 := by
  by_contra hy
  obtain ⟨h', _⟩ := qDouble h hy
  let u := (x ^ 2 - 1) / (2 * y)
  have hx : qDX (-1) x y = u ^ 2 := by
    unfold qDX u
    rw [div_pow, mul_pow, sub_eq_add_neg]
    norm_num
  have hu : u ≠ 0 := by
    intro h0
    have h1 : x ^ 2 = 1 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by positivity))
    have h2 := qEquation h
    rw [h1] at h2
    rcases sq_eq_one_iff.mp h1 with hx' | hx'
    · have h3 : y ^ 2 = ((2 : ℤ) : ℚ) := by rw [hx'] at h2; norm_num at h2 ⊢; exact h2
      obtain ⟨n, hn⟩ := qIntegralSq h3
      rw [← hn] at h3
      have h4 : n ^ 2 = 2 := by exact_mod_cast h3
      have h5 : 2 ^ 2 ∣ (2 : ℤ) := by
        have h6 := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ n ^ 2 by rw [h4])
        exact h4 ▸ pow_dvd_pow_of_dvd h6 2
      norm_num at h5
    · rw [hx'] at h2
      nlinarith [sq_nonneg y]
  apply qFermatRational (v := qDY (-1) x y / u) hu
  rw [div_pow (qDY (-1) x y) u, qEquation h', hx]
  field_simp
  ring

/-- Every rational point on the nonsquare twist with parameter minus one is killed by two. -/
theorem qMinusOneRankZero (P : (qCurve (-1)).Point) : 2 • P = 0 := by
  cases P with
  | zero => change 2 • (0 : (qCurve (-1)).Point) = 0; simp
  | some x y h => exact qDoubleZero h (qMinusOneAffine h)

end QuarticAndSexticTwistsMordell
