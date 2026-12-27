module
public import LehmerHedgehogAndHankelSystems.LhhDworkFrobenius
public import LehmerHedgehogAndHankelSystems.LhhExcess

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-- Compositional inversion of ((1+pX)^p-1)/p² in the integer series ring. -/
lemma universal_p_root :
    ∃ B : PowerSeries ℤ, constantCoeff B = 0 ∧
      ((p : PowerSeries ℤ) * B + 1) ^ p - 1 = (p : PowerSeries ℤ)^2 * X := by
  obtain ⟨A,ha⟩ := twice_divisible hp.out (X : PowerSeries ℤ) 1
  rw [one_pow] at ha
  have hne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have h0 : constantCoeff A = 0 := by
    have hc := congrArg constantCoeff ha
    rw [map_sub, map_pow, map_add, map_mul, constantCoeff_X, mul_zero, zero_add,
      map_one, one_pow, sub_self, map_mul, map_pow, map_natCast] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hne
  have h1 : IsUnit (coeff 1 A) := by
    have hc := congrArg (coeff 1) ha
    rw [map_sub, frobenius_linear p (by simp), map_add, coeff_natCast_mul, coeff_one_X,
      coeff_one, ite_eq_right (by decide), add_zero, sub_zero, mul_one, ← sq,
      ← Nat.cast_pow (α := PowerSeries ℤ), coeff_natCast_mul, Nat.cast_pow] at hc
    have he : coeff 1 A = 1 := mul_left_cancel₀ hne (hc.symm.trans (mul_one _).symm)
    rw [he]
    exact isUnit_one
  let B := A.substInvOfIsUnit h1
  have hb : constantCoeff B = 0 := constantCoeff_substInvOfIsUnit A h1
  have hs := HasSubst.of_constantCoeff_zero' hb
  have hc := congrArg (substAlgHom (R := ℤ) hs) ha
  rw [map_sub, map_pow, map_add, map_mul, map_natCast, substAlgHom_X, map_one, map_mul,
    map_pow, map_natCast, coe_substAlgHom, subst_substInvOfIsUnit_right A h0 h1] at hc
  exact ⟨B, hb, hc⟩

lemma integral_p_root_of_square {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    ∃ F : PowerSeries ℤ, constantCoeff F = 1 ∧
      F ^ p - 1 = (p : PowerSeries ℤ) ^ 2 * G := by
  obtain ⟨B,hb,he⟩ := universal_p_root p
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hc := congrArg (substAlgHom (R := ℤ) hs) he
  rw [map_sub, map_pow, map_add, map_mul, map_natCast, map_one, map_mul,
    map_pow, map_natCast, substAlgHom_X, coe_substAlgHom] at hc
  refine ⟨(p : PowerSeries ℤ) * subst G B + 1, ?_, hc⟩
  rw [map_add, map_mul, subst_zero_constant hg hb, mul_zero, zero_add, map_one]

lemma integral_p_root_requires_square (F : PowerSeries ℤ)
    (hd : (p : PowerSeries ℤ) ∣ F ^ p - 1) :
    (p : PowerSeries ℤ)^2 ∣ F ^ p - 1 := by
  obtain ⟨A,hA⟩ := hd
  let π := Int.castRingHom (ZMod p)
  have : CharP (PowerSeries (ZMod p)) p := by
    constructor
    intro n
    rw [← map_natCast (C (R := ZMod p)), ← map_zero (C (R := ZMod p)),
      C_injective.eq_iff, ZMod.natCast_eq_zero_iff]
  have he : PowerSeries.map π (F - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, ← map_one (PowerSeries.map π),
      ← map_sub, hA, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hd' (n : ℕ) : (p : ℤ) ∣ coeff n (F - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change π _ = _
    rw [← coeff_map, he, map_zero]
  choose b hb using hd'
  have h : F - 1 = p * PowerSeries.mk b := by
    ext n
    rw [coeff_natCast_mul, coeff_mk, hb]
  have hv := twice_divisible hp.out (PowerSeries.mk b) 1
  rw [← h, sub_add_cancel, one_pow] at hv
  exact hv

/-- Exact global threshold when the ratio is already congruent to one
modulo p. The quantifier on the left requires a root integral at all primes. -/
theorem integral_frobenius_root_iff {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    (∃ F : PowerSeries ℤ, constantCoeff F = 1 ∧
      F ^ p * expand p hp.out.ne_zero P = P ^ p) ↔
    (p : PowerSeries ℤ)^2 ∣ P ^ p - expand p hp.out.ne_zero P := by
  have hu : IsUnit (expand p hp.out.ne_zero P) :=
    isUnit_iff_constantCoeff.mpr (by simp [h0])
  constructor
  · rintro ⟨F,_,he⟩
    obtain ⟨A,hA⟩ := frobenius_difference p P
    obtain ⟨B,hB⟩ := hu.dvd (a := A)
    have hh : F ^ p - 1 = p * B := by
      apply mul_right_cancel₀ hu.ne_zero
      rw [sub_mul, one_mul, he, hA, hB]
      ring
    have ht := dvd_mul_of_dvd_left (integral_p_root_requires_square p F ⟨B,hh⟩)
      (expand p hp.out.ne_zero P)
    rw [sub_mul, one_mul, he] at ht
    exact ht
  rintro ⟨A,hA⟩
  obtain ⟨B,hB⟩ := hu.dvd (a := A)
  have hb : constantCoeff B = 0 := by
    have hc := congrArg constantCoeff hA
    rw [hB, map_sub, map_pow, constantCoeff_expand, h0, one_pow, sub_self, map_mul, map_pow,
      map_natCast, map_mul, constantCoeff_expand, h0, one_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  obtain ⟨F,hf,he⟩ := integral_p_root_of_square p hb
  refine ⟨F,hf,?_⟩
  rw [sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp hA, hB]
  ring

lemma polynomial_square_dvd (p : ℕ) (Q : Polynomial ℤ) :
    ((p : PowerSeries ℤ) ^ 2 ∣ (Q : PowerSeries ℤ)) ↔
    ((p : Polynomial ℤ) ^ 2 ∣ Q) := by
  rw [← Nat.cast_pow (α := Polynomial ℤ), ← Nat.cast_pow (α := PowerSeries ℤ),
    ← map_natCast (Polynomial.C (R := ℤ)), Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · rintro ⟨B,hB⟩ n
    rw [← Polynomial.coeff_coe, hB, coeff_natCast_mul]
    exact dvd_mul_right _ _
  intro h
  choose b hb using h
  refine ⟨PowerSeries.mk b, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, coeff_natCast_mul, coeff_mk, hb]

/-- The normalized root exists in the full integer power series ring exactly
on the polynomial congruence class given by contraction modulo p². -/
theorem polynomial_frobenius_root_iff {P : Polynomial ℤ} (h0 : P.coeff 0 = 1) :
    (∃ F : PowerSeries ℤ, constantCoeff F = 1 ∧
      F ^ p * expand p hp.out.ne_zero (P : PowerSeries ℤ) = (P : PowerSeries ℤ) ^ p) ↔
    (p : Polynomial ℤ)^2 ∣ P - (Polynomial.contract p P)^p := by
  have he : expand p hp.out.ne_zero (P : PowerSeries ℤ) =
      (Polynomial.expand ℤ p P : PowerSeries ℤ) := by
    ext n
    rw [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_expand hp.out.pos]
  have hc : constantCoeff (P : PowerSeries ℤ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, h0]
  rw [integral_frobenius_root_iff p hc, he, ← Polynomial.coe_pow, ← Polynomial.coe_sub,
    polynomial_square_dvd, excess_iff hp.out h0]

lemma rescale_modulus {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) (m : ℕ) :
    (m : PowerSeries ℤ) ∣ rescale (m : ℤ) P - 1 := by
  have hd (n : ℕ) : (m : ℤ) ∣ coeff n (rescale (m : ℤ) P - 1) := by
    cases n with
    | zero =>
      rw [map_sub, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, h0, map_one,
        sub_self]
      exact dvd_zero _
    | succ n =>
      rw [map_sub, coeff_rescale, coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _
  choose b hb using hd
  refine ⟨PowerSeries.mk b, ?_⟩
  ext n
  rw [coeff_natCast_mul, coeff_mk, hb]

lemma first_coefficient_square {P : PowerSeries ℤ}
    (h0 : constantCoeff P = 1)
    (hd : (p : PowerSeries ℤ)^2 ∣ P ^ p - expand p hp.out.ne_zero P) :
    (p : ℤ) ∣ coeff 1 P := by
  obtain ⟨A,ha⟩ := hd
  have he := congrArg (coeff 1) ha
  rw [map_sub, frobenius_linear p h0, coeff_expand_of_not_dvd p _ _ hp.out.not_dvd_one,
    sub_zero, sq, mul_assoc, coeff_natCast_mul, coeff_natCast_mul] at he
  exact ⟨_, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0) he⟩

lemma first_scale_square {P : PowerSeries ℤ} (h0 : constantCoeff P = 1)
    (hd : (p : PowerSeries ℤ)^2 ∣ rescale (p : ℤ) P ^ p -
      expand p hp.out.ne_zero (rescale (p : ℤ) P)) : (p : ℤ) ∣ coeff 1 P := by
  obtain ⟨B,hB⟩ := rescale_modulus h0 p
  have ht := twice_divisible hp.out B 1
  rw [← hB, sub_add_cancel, one_pow] at ht
  have hu := dvd_sub ht hd
  rw [sub_sub_sub_cancel_left] at hu
  obtain ⟨A,ha⟩ := hu
  have he := congrArg (coeff (p * 1)) ha
  rw [map_sub, coeff_expand_mul, coeff_rescale, pow_one, coeff_one, mul_one,
    ite_eq_right hp.out.ne_zero, sub_zero, sq, mul_assoc, coeff_natCast_mul, coeff_natCast_mul] at he
  exact ⟨_, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0) he⟩

lemma higher_scale_square {P : PowerSeries ℤ} (h0 : constantCoeff P = 1)
    {c : ℕ} (hc : 2 ≤ c) : (p : PowerSeries ℤ)^2 ∣ rescale ((p : ℤ)^c) P ^ p -
      expand p hp.out.ne_zero (rescale ((p : ℤ)^c) P) := by
  have ht := rescale_modulus h0 (p ^ c)
  rw [Nat.cast_pow, Nat.cast_pow] at ht
  have hd := (pow_dvd_pow (p : PowerSeries ℤ) hc).trans ht
  have hu := map_dvd (expand p hp.out.ne_zero) hd
  rw [map_sub, map_one, map_pow, map_natCast] at hu
  obtain ⟨B,hB⟩ := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  have hv := twice_divisible hp.out B 1
  rw [← hB, sub_add_cancel, one_pow] at hv
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hv hu

/-- The least integral rescaling of P, before the Frobenius substitution,
is exactly p² whenever the linear coefficient is a p-adic unit. -/
theorem rescaled_root_threshold {P : PowerSeries ℤ} (h0 : constantCoeff P = 1)
    (h1 : ¬ (p : ℤ) ∣ coeff 1 P) (c : ℕ) :
    (∃ F : PowerSeries ℤ, constantCoeff F = 1 ∧
      F ^ p * expand p hp.out.ne_zero (rescale ((p : ℤ)^c) P) =
        rescale ((p : ℤ)^c) P ^ p) ↔ 2 ≤ c := by
  have hc : constantCoeff (rescale ((p : ℤ)^c) P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]
    exact h0
  rw [integral_frobenius_root_iff p hc]
  refine ⟨fun h => ?_, higher_scale_square p h0⟩
  by_contra! ht
  interval_cases c
  · simp only [pow_zero, rescale_one, RingHom.id_apply] at h
    exact h1 (first_coefficient_square p h0 h)
  rw [pow_one] at h
  exact h1 (first_scale_square p h0 h)

#print axioms universal_p_root
#print axioms integral_p_root_of_square
#print axioms integral_p_root_requires_square
#print axioms integral_frobenius_root_iff
#print axioms polynomial_square_dvd
#print axioms polynomial_frobenius_root_iff
#print axioms rescale_modulus
#print axioms first_coefficient_square
#print axioms first_scale_square
#print axioms higher_scale_square
#print axioms rescaled_root_threshold

end
end LehmerHedgehogAndHankelSystems

