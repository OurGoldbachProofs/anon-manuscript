module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReciprocal
public import SingmasterPascalAndErdosMoserSystems.SpmEmIntersections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def correction (m : ℕ) : ℚ :=
  1 / (m - 1 : ℚ) + 2 / (m + 1 : ℚ) + 2 / (2 * m - 1 : ℚ) + 4 / (2 * m + 1 : ℚ)

theorem Solution.moser {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    19 / 6 ≤ weight (moserPrimes m) + correction m := by
  have h1 := h.minus.lower (by decide)
  have h2 := h.plus.lower (by decide)
  have h3 := (h.double_minus hm).lower (by decide)
  have h4 := (h.double_plus hm).lower (by decide)
  have hr := h.mod_eight
  have he : (((m + 1) / 2 : ℕ) : ℚ) = (m + 1 : ℚ) / 2 := by
    rw [Nat.cast_div (show 2 ∣ m + 1 by omega) (by norm_num), Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
  rw [h.half_support, he, Nat.cast_one, div_div_eq_mul_div, one_mul] at h2
  rw [Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at h1
  rw [Nat.cast_sub (by omega)] at h3
  push_cast at h3 h4
  have hn := weight_union (m - 1).primeFactors (m + 1).primeFactors
  have hf := weight_union (2 * m - 1).primeFactors (2 * m + 1).primeFactors
  have hu := weight_union (nearPrimes m) (farPrimes m)
  rw [h.near_overlap hm, show weight {2} = 1 / 2 by norm_num [weight]] at hn
  rw [far_disjoint hm, show weight ∅ = 0 by simp [weight]] at hf
  rw [h.cross_overlap hm, show weight {3} = 1 / 3 by norm_num [weight]] at hu
  unfold correction moserPrimes
  unfold nearPrimes farPrimes at hu ⊢
  linarith

end Spm.Em
