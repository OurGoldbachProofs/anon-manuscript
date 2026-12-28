import ZariskiCancellationCharZeroDimThree.ZczLNormRigidity
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Degree.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {F : Type*} [Field F]

/-- Express anisotropy using an ambient field instead of a fraction-ring
construction. The injection can be the canonical map to the fraction field. -/
theorem lnd_norm_anisotropic {A : Type*} [CommRing A] (f : A →+* F)
    (hf : Function.Injective f) {b : A} (hs : ¬ IsSquare (-(f b ^ 3))) :
    ∀ x y : A, y ≠ 0 → x ^ 2 + y ^ 2 * b ^ 3 ≠ 0 := by
  intro x y hy he
  have hy' : f y ≠ 0 := (map_ne_zero_iff f hf).mpr hy
  apply hs
  refine (isSquare_iff_exists_sq _).mpr ⟨f x / f y, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ hy'), neg_mul, mul_comm, eq_comm,
    ← add_eq_zero_iff_eq_neg]
  simpa only [map_add, map_mul, map_pow, map_zero] using congrArg f he

theorem orbit_nonsquare {b : Polynomial F} (hb : b = Polynomial.C (b.eval 0))
    (hs : ¬ IsSquare (-(b.eval 0 ^ 3))) :
    ∀ x y : Polynomial F, y ≠ 0 → x ^ 2 + y ^ 2 * b ^ 3 ≠ 0 := by
  intro x y hy he
  have hn := congrArg Polynomial.leadingCoeff (add_eq_zero_iff_eq_neg.mp he)
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_neg,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow,
    hb, Polynomial.leadingCoeff_C] at hn
  apply hs
  refine (isSquare_iff_exists_sq _).mpr ⟨x.leadingCoeff / y.leadingCoeff, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hy)),
    neg_mul, mul_comm]
  exact hn.symm

/-- The polynomial orbit obstruction of Chitayat, lines 1390–1414.
No Mason–Stothers theorem is needed for this special weight pattern. -/
theorem chitayat_orbit [CharZero F] {a b d N : Polynomial F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hn : N ≠ 0) (h : d ^ 2 + a ^ 2 * b ^ 3 = N)
    (hdeg : N.natDegree ≤ 1) (hs : ¬ IsSquare (-(b.eval 0 ^ 3))) :
    a = Polynomial.C (a.eval 0) ∧ d = Polynomial.C (d.eval 0) ∧ b = Polynomial.C (b.eval 0) := by
  have hD : IsLND (Polynomial.derivative' (R := F)) :=
    fun p => ⟨p.natDegree + 1, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  subst N
  have hN : Polynomial.derivative' (Polynomial.derivative' (d ^ 2 + a ^ 2 * b ^ 3)) = 0 :=
    Polynomial.iterate_derivative_eq_zero (x := 2) (Nat.lt_succ_of_le hdeg)
  have hc : ∀ p : Polynomial F, Polynomial.derivative' p = 0 → p = Polynomial.C (p.eval 0) := by
    intro p hp
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_derivative_eq_zero hp
  have hf := hc b (lnd_fixes_cube hD ha hb hd hn hN)
  obtain ⟨ha', hd', _⟩ := lnd_norm_rigidity hD ha hd (orbit_nonsquare hf hs) hN
  exact ⟨hc a ha', hc d hd', hf⟩

end ZariskiCancellationCharZeroDimThree
