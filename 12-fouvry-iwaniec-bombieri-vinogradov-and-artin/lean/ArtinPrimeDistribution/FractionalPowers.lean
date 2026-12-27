import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.FractionalPowers

/-- Exponent budget after the shift average in a single progression. -/
theorem bilinear (n d η : ℚ) (hn : 2/7 ≤ n) (hd : d ≤ 59/1000)
    (he : η ≤ 7/400) :
    η < (36/1000)/2 ∧ η < (n-3*d-36/1000)/4 := by
  constructor <;> linarith

theorem linear (m d η : ℚ) (hm : m ≤ 4/7) (hd : d ≤ 59/1000)
    (he : η ≤ 7/400) : η < (2-3*m-3*d)/6 := by linarith

theorem middle (n d η : ℚ) (hn : 603/1250 ≤ n) (hd : d ≤ 1/8)
    (he : η ≤ 7/400) :
    η < (36/1000)/2 ∧ η < (n-3*d-36/1000)/4 := by
  constructor <;> linarith

theorem endpoints (η : ℚ) (he : η ≤ 7/400) :
    603/1250 + 1/2 < 1-η ∧ 2*(1-636/1250) < 1-η ∧ η < 9/500 := by
  constructor
  · linarith
  constructor <;> linarith

/-- The upper sieve for the rough cofactor and the lower sieve on the primes. -/
theorem comparison {a b v : ℚ} (ha : 0 < a) (hb : b ≤ 115/100*a)
    (hp : 0 ≤ v) (hv : v ≤ 54/1000) :
    16*v*b < a := by
  have h := mul_le_mul hb hv hp (by positivity)
  linarith

theorem higher_rank (r η : ℚ) (hr : 2 ≤ r)
    (hd : η * (1+r) < r/21) :
    ∃ z : ℚ, η < r*z ∧ 2*z < 2/21-2*η := by
  have h : 0 < r := by linarith
  refine ⟨(η/r + (1/21-η))/2, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

end ArtinPrimeDistribution.FractionalPowers
