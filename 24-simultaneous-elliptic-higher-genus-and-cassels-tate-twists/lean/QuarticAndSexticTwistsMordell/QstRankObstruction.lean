module

public import QuarticAndSexticTwistsMordell.QstSexticNormalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

theorem rankYNonzero {x y : ℚ} (h : (sCurve 113).Nonsingular x y) : y ≠ 0 := by
  intro h0
  have he := sEquation h
  have hx : x ^ 3 = ((-113 : ℤ) : ℚ) := by rw [h0] at he; norm_num at he ⊢; linarith
  have h3 : x.num ^ 3 = (-113 : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, sRatInt (by decide) hx, hx]
  have hm := (show Odd 3 by decide).strictMono_pow (R := ℤ)
  rcases le_or_gt x.num (-5) with hl | hg
  · have := hm.monotone hl
    omega
  · have := hm.monotone (show -4 ≤ x.num by omega)
    omega

theorem rankNoTwo (P : (sCurve 113).Point) (he : P + P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨_, _, h', hD, _⟩ := sDouble h (rankYNonzero h)
    exact (Point.some_ne_zero h' (hD.symm.trans he)).elim

/-- Clear the half-point equation in lowest terms, preserving the
homogeneous fourth degree at the point at infinity. -/
theorem rankHomogeneous {t : ℚ} {a b : ℤ}
    (he : b * (t * (t ^ 3 - 8 * 113)) = 4 * a * (t ^ 3 + 113)) :
    b * t.num * (t.num ^ 3 - 904 * (t.den : ℤ) ^ 3) =
      4 * a * (t.den : ℤ) * (t.num ^ 3 + 113 * (t.den : ℤ) ^ 3) := by
  have hn : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  rw [← Rat.num_div_den t] at he
  field_simp at he
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

theorem rankModObstruction {p : ℕ} [Nontrivial (ZMod p)] {a b : ℤ}
    (hm : ∀ u v : ZMod p, b * u * (u ^ 3 - 904 * v ^ 3) =
      4 * a * v * (u ^ 3 + 113 * v ^ 3) → u = 0 ∧ v = 0)
    (t : ℚ) : b * (t * (t ^ 3 - 8 * 113)) ≠ 4 * a * (t ^ 3 + 113) := by
  intro he
  have hh := congrArg (Int.cast : ℤ → ZMod p) (rankHomogeneous he)
  push_cast at hh
  obtain ⟨hu, hv⟩ := hm _ _ hh
  have hg : t.num.gcd (t.den : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact t.reduced
  have hbez := Int.gcd_eq_gcd_ab t.num t.den
  rw [hg] at hbez
  have hh' := congrArg (Int.cast : ℤ → ZMod p) hbez
  push_cast at hh'
  simp [hu, hv] at hh'

theorem rankNoHalf {x y : ℚ} {h : (sCurve 113).Nonsingular x y}
    (p : ℕ) (hp : p ≠ 1) (a b : ℤ) (hx : x * b = a)
    (hm : ∀ u v : ZMod p, b * u * (u ^ 3 - 904 * v ^ 3) =
      4 * a * v * (u ^ 3 + 113 * v ^ 3) → u = 0 ∧ v = 0)
    (T : (sCurve 113).Point) : T + T ≠ Point.some x y h := by
  intro he
  cases T with
  | zero => exact Point.some_ne_zero h (he.symm.trans (zero_add _))
  | some t r hr =>
    have hr0 := rankYNonzero hr
    obtain ⟨u, v, h', hD, hu⟩ := sDouble hr hr0
    have hx' : u = x := (Point.some.inj (hD.symm.trans he)).1
    have hden : 4 * (t ^ 3 + ((113 : ℤ) : ℚ)) ≠ 0 := by
      rw [← sEquation hr]
      exact mul_ne_zero (by decide) (pow_ne_zero 2 hr0)
    have hu' := (eq_div_iff hden).mp hu
    rw [hx'] at hu'
    norm_num at hu'
    let : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp
    apply rankModObstruction hm t
    rw [← hx]
    linear_combination -(b : ℚ) * hu'

end QuarticAndSexticTwistsMordell

