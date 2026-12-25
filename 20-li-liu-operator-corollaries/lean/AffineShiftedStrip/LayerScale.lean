import AffineShiftedStrip.PrimeSieve

namespace AffineShiftedStrip.Sieve
open Singular PrimeLayers
noncomputable section
set_option maxHeartbeats 1000000

/-- Each conductor may occur in q^j moduli, with the normalization before
the logarithmic totient factor. -/
def scaled (K : Type*) [Field K] [Fintype K] (k n j : ℕ) : ℝ :=
  let q : ℝ := Fintype.card K
  q^j * primitiveMoment K k n / (q^(2*(k+j)) * q^n)

theorem scale_sieve {q : ℝ} (hq : 1 < q) (k n j : ℕ) :
    q^j * (q^(max n (2*k)) * ((n:ℝ)*q^n)) / (q^(2*(k+j)) * q^n) ≤
      n * (q^(-(j:ℝ)) + q^((n:ℝ)-2*((k:ℝ)+j)+j)) := by
  have hq' : 0 < q := by linarith
  have le : q^(max n (2*k)) ≤ q^(2*k) + q^n := by
    rcases le_total n (2*k) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_left h]; exact le_add_of_nonneg_left (by positivity)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (by positivity)) (by positivity))
    (by positivity)) (le_of_eq ?_)
  rw [Real.rpow_neg hq'.le,Real.rpow_natCast,Real.rpow_add hq',Real.rpow_sub hq',
    Real.rpow_natCast,Real.rpow_natCast,show 2*((k:ℝ)+j) = ((2*(k+j):ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [Nat.mul_add,pow_add,mul_comm 2 j,pow_mul q j]
  field_simp

theorem scale_weil {q : ℝ} (hq : 1 < q) (k n j : ℕ) :
    q^j * (q^(2*k) * (((k:ℝ)+j)^2*q^n)) / (q^(2*(k+j)) * q^n) =
      ((k:ℝ)+j)^2 * q^(-(j:ℝ)) := by
  have hq' : 0 < q := by linarith
  rw [Real.rpow_neg hq'.le, Real.rpow_natCast, Nat.mul_add, pow_add, mul_comm 2 j,pow_mul q j]
  field_simp

theorem unconditional_layer (K : Type*) [Field K] [Fintype K] (k n j : ℕ) :
    let q : ℝ := Fintype.card K
    scaled K k n j ≤ n*(q^(-(j:ℝ)) + q^((n:ℝ)-2*((k:ℝ)+j)+j)) := by
  have hq : 1 < (Fintype.card K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prime_largeSieve K k n) (by positivity)) (by positivity))
    (scale_sieve hq k n j)

theorem two_branches {K : Type*} [Field K] [Fintype K] (k n j : ℕ)
    (weil : ∀ g : Monics K k, ∀ χ : MulChar (AdjoinRoot g.val) ℂ, Primitive χ →
      ‖S n χ‖ ^ 2 ≤ ((k:ℝ)+j)^2 * (Fintype.card K:ℝ)^n) :
    let q : ℝ := Fintype.card K
    scaled K k n j ≤ min (((k:ℝ)+j)^2*q^(-(j:ℝ)))
      (n*(q^(-(j:ℝ)) + q^((n:ℝ)-2*((k:ℝ)+j)+j))) := by
  have hq : 1 < (Fintype.card K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  refine le_min ?_ (unconditional_layer K k n j)
  have h := prime_pointwise (n := n) (K := K) (k := k) (k+j) (by simpa only [Nat.cast_add] using weil)
  rw [Nat.cast_add] at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq (scale_weil hq k n j)

end
end AffineShiftedStrip.Sieve
