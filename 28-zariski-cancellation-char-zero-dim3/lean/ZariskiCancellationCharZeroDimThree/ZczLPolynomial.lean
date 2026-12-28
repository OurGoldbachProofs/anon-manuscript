import ZariskiCancellationCharZeroDimThree.ZczLLeibniz
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [CommRing k]

/-- Local nilpotence may be checked separately on an arbitrary set of
polynomial variables, with no uniformity requirement. -/
theorem polynomial_lnd_iff (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :
    IsLND D ↔ ∀ i : σ, ∃ n : ℕ, (D^[n]) (MvPolynomial.X i) = 0 := by
  constructor
  · exact fun h i => h _
  · intro h p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨1, D.map_algebraMap a⟩
    | add _ _ hp hq => exact lnd_add_killed hp hq
    | mul_X _ i hp => exact lnd_mul_killed hp (h i)

/-- This proof works over commutative rings of every characteristic. -/
theorem pderiv_isLND (i : σ) : IsLND (MvPolynomial.pderiv (R := k) i) := by
  apply (polynomial_lnd_iff _).mpr
  intro j
  refine ⟨2, ?_⟩
  change MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ k)) = 0
  by_cases h : j = i
  · rw [h, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one]
  · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]

theorem pderiv_ne_zero [Nontrivial k] (i : σ) :
    MvPolynomial.pderiv (R := k) i ≠ 0 := by
  intro h
  have he := MvPolynomial.pderiv_X_self (R := k) i
  rw [h] at he
  exact zero_ne_one he

/-- Subtracting a single unit vector in a positive coordinate gives
a coefficient identity useful in all characteristics. -/
theorem pderiv_zero_coeff {p : MvPolynomial σ k} {m : σ →₀ ℕ} {i : σ}
    (hm : m i ≠ 0) (h : MvPolynomial.pderiv i p = 0) :
    p.coeff m * (m i : k) = 0 := by
  classical
  have hx := MvPolynomial.coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.sub_add_single_one_cancel hm,
    ← Nat.cast_add_one, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)] at hx
  exact hx.symm

end ZariskiCancellationCharZeroDimThree
