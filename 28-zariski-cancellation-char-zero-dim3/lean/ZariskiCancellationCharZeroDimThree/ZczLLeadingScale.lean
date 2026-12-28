import ZariskiCancellationCharZeroDimThree.ZczLLeadingNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {D E : Derivation k A A} {F H : ℤ → AddSubgroup A} {e : ℤ}

theorem natPower_preserves_subgroup (G : AddSubgroup A) (n m : ℕ) {x : A} (hx : x ∈ G) :
    (n : A) ^ m * x ∈ G := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul]
  exact G.nsmul_mem hx _

/-- If the second scaling preserves the filtration and homogeneous
pieces, the first leading component inherits its eigenvalue. -/
theorem leading_scale
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    (hs : ∀ (i : ℤ) (x : A), x ∈ H i → x ∈ F (i - 1) → x = 0)
    (τ : A →ₐ[k] A)
    (hf : ∀ (j : ℤ) (x : A), x ∈ F j → τ x ∈ F j)
    (hh : ∀ (j : ℤ) (x : A), x ∈ H j → τ x ∈ H j)
    {i : ℤ} {b : A} (hb : b ∈ H i) {r n : ℕ} (he : (r : A) ^ n * τ (D b) = D b) :
    (r : A) ^ n * τ (E b) = E b := by
  have hu := hE _ _ hb
  have hv := hl _ _ hb
  have hw := natPower_preserves_subgroup _ r n (hf _ _ hv)
  rw [map_sub, mul_sub, he] at hw
  apply sub_eq_zero.mp
  apply hs (i + e) _ ((H _).sub_mem (natPower_preserves_subgroup _ r n (hh _ _ hu)) hu)
  have hc := (F _).sub_mem hv hw
  rw [sub_sub_sub_cancel_left, sub_add_eq_add_sub] at hc
  exact hc

end ZariskiCancellationCharZeroDimThree
