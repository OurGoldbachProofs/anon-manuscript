module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-! The normalized abscissa t = x³/(4k) obeys a single rational recurrence on
every member of the family. Away from four values it has a strictly increasing
integer height at the prime two. -/

lemma sValTwo : padicValRat 2 2 = 1 := by
  exact_mod_cast padicValRat.self (p := 2) (by decide)

lemma sValFour : padicValRat 2 4 = 2 := by
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, sValTwo]
  norm_num

lemma sValFiftyFour : padicValRat 2 54 = 1 := by
  have h : padicValRat 2 27 = 0 := by
    rw [show (27 : ℚ) = ((27 : ℤ) : ℚ) by norm_num, padicValRat.of_int]
    exact_mod_cast (padicValInt.eq_zero_iff (p := 2) (z := 27)).mpr (by decide)
  rw [show (54 : ℚ) = 2 * 27 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    sValTwo, h, add_zero]

lemma sValOdd {t : ℚ} (h : t ≠ 0) (hu : t + 1 ≠ 0) (ht : padicValRat 2 t = 0) :
    0 < padicValRat 2 (t + 1) := by
  have hd : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  have hv := t.num_or_den_zero_padicVal Nat.prime_two
  rw [padicValRat_def] at ht
  have hn0 : padicValInt 2 t.num = 0 := by omega
  have hd0 : padicValInt 2 (t.den : ℤ) = 0 := by rw [padicValInt.of_nat]; omega
  have hn := Rat.num_ne_zero.mpr h
  have hn' := padicValInt.eq_zero_iff.mp hn0
  have hd' := padicValInt.eq_zero_iff.mp hd0
  have hs : (2 : ℤ) ∣ t.num + t.den := by omega
  have he : t + 1 = ((t.num + (t.den : ℤ) : ℤ) : ℚ) / ((t.den : ℤ) : ℚ) := by
    push_cast
    rw [add_div, Rat.num_div_den, div_self (by exact_mod_cast t.den_nz)]
  have hne : t.num + (t.den : ℤ) ≠ 0 := by
    intro h0
    apply hu
    rw [he, h0, Int.cast_zero, zero_div]
  have hpos : padicValInt 2 (t.num + (t.den : ℤ)) ≠ 0 := by
    simp [padicValInt.eq_zero_iff, hne, hs]
  rw [he, padicValRat.div (by exact_mod_cast hne) (by exact_mod_cast hd),
    padicValRat.of_int, padicValRat.of_int, hd0]
  omega

def sStep (t : ℚ) : ℚ := t * (t - 2) ^ 3 / (4 * t + 1) ^ 3

def sRegular (t : ℚ) : Prop :=
  t ≠ 0 ∧ t - 2 ≠ 0 ∧ 4 * t + 1 ≠ 0 ∧ t + 1 ≠ 0

noncomputable def sEscape (t : ℚ) : ℤ :=
  if padicValRat 2 t < 0 then -padicValRat 2 t
  else if 0 < padicValRat 2 t then padicValRat 2 t
  else padicValRat 2 (t + 1)

lemma sUnitEscape {t : ℚ} (hr : sRegular t) (ht : padicValRat 2 t = 0)
    (hd : padicValRat 2 (4 * t + 1) = 0) :
    sStep t + 1 ≠ 0 ∧ padicValRat 2 (sStep t + 1) = padicValRat 2 (t + 1) + 1 := by
  obtain ⟨hx, _, hz, hu⟩ := hr
  have hv := sValOdd hx hu ht
  have hv₁ : padicValRat 2 ((t + 1) ^ 3) = 3 * padicValRat 2 (t + 1) := by
    rw [padicValRat.pow]; norm_num
  have hv₂ : padicValRat 2 (54 * t ^ 2) = 1 := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx), sValFiftyFour,
      padicValRat.pow, ht, mul_zero, add_zero]
  have hw : (t + 1) ^ 3 + 54 * t ^ 2 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, padicValRat.neg, hv₂] at hv₁
    omega
  have hw' := padicValRat.add_eq_min (p := 2) hw (pow_ne_zero _ hu)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (by omega)
  have hh : sStep t + 1 = (t + 1) * ((t + 1) ^ 3 + 54 * t ^ 2) / (4 * t + 1) ^ 3 := by
    unfold sStep
    rw [div_add_one (pow_ne_zero _ hz)]
    ring
  rw [hh]
  refine ⟨div_ne_zero (mul_ne_zero hu hw) (pow_ne_zero _ hz), ?_⟩
  rw [padicValRat.div (mul_ne_zero hu hw) (pow_ne_zero _ hz),
    padicValRat.mul hu hw, padicValRat.pow (4 * t + 1), hd]
  omega

lemma sRegular_of_val {t : ℚ} (hv : padicValRat 2 t < -2 ∨ 1 < padicValRat 2 t) :
    sRegular t := by
  have ht : t ≠ 0 := by
    intro he
    rw [he, padicValRat.zero] at hv
    omega
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro he
    rw [sub_eq_zero.mp he, sValTwo] at hv
    omega
  · intro he
    have h := padicValRat.mul (p := 2) (show (4 : ℚ) ≠ 0 by norm_num) ht
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg, padicValRat.one, sValFour] at h
    omega
  · intro he
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg, padicValRat.one] at hv
    omega

lemma sEscape_step {t : ℚ} (hr : sRegular t) :
    sRegular (sStep t) ∧ sEscape t < sEscape (sStep t) := by
  obtain ⟨hx, hy, hz, hu⟩ := hr
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hd := padicValRat.mul (p := 2) h4 hx
  rw [sValFour] at hd
  have hmn := padicValRat.min_le_padicValRat_add (p := 2) hz
  rw [padicValRat.one] at hmn
  have hn : sStep t ≠ 0 := div_ne_zero (mul_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hz)
  have hv : padicValRat 2 (sStep t) =
      padicValRat 2 t + 3 * padicValRat 2 (t - 2) - 3 * padicValRat 2 (4 * t + 1) := by
    rw [sStep, padicValRat.div (mul_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hz),
      padicValRat.mul hx (pow_ne_zero _ hy), padicValRat.pow, padicValRat.pow]
    norm_num
  have hl : padicValRat 2 t ≤ 0 → padicValRat 2 (t - 2) = padicValRat 2 t := by
    intro h
    rw [sub_eq_add_neg] at hy ⊢
    exact padicValRat.add_eq_of_lt hy hx (by norm_num) (by rw [padicValRat.neg, sValTwo]; omega)
  have hd0 : 0 ≤ padicValRat 2 t → padicValRat 2 (4 * t + 1) = 0 := by
    intro h
    rw [padicValRat.add_eq_min hz (mul_ne_zero h4 hx) one_ne_zero
      (by rw [padicValRat.one]; omega), padicValRat.one]
    omega
  rcases lt_trichotomy (padicValRat 2 t) 0 with h | h | h
  · have h₁ := hl h.le
    refine ⟨sRegular_of_val (.inl (by omega)), ?_⟩
    unfold sEscape
    rw [ite_eq_left h, ite_eq_left (show padicValRat 2 (sStep t) < 0 by omega)]
    omega
  · have h₁ := hl h.le
    have h₂ := hd0 h.ge
    have h₃ : padicValRat 2 (sStep t) = 0 := by omega
    obtain ⟨hneq, he⟩ := sUnitEscape ⟨hx, hy, hz, hu⟩ h h₂
    refine ⟨⟨hn, ?_, ?_, hneq⟩, ?_⟩
    · intro heq
      rw [sub_eq_zero.mp heq, sValTwo] at h₃
      contradiction
    · intro heq
      have hh := padicValRat.mul (p := 2) h4 hn
      rw [eq_neg_of_add_eq_zero_left heq, padicValRat.neg, padicValRat.one, sValFour] at hh
      omega
    · simp [sEscape, h, h₃, he]
  · have h₂ := hd0 h.le
    have h₁ : 1 ≤ padicValRat 2 (t - 2) := by
      rw [sub_eq_add_neg] at hy ⊢
      have hm := padicValRat.min_le_padicValRat_add (p := 2) hy
      rw [padicValRat.neg, sValTwo] at hm
      omega
    refine ⟨sRegular_of_val (.inr (by omega)), ?_⟩
    have hp : 0 < padicValRat 2 (sStep t) := by omega
    rw [sEscape, sEscape, ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right hp.not_gt, ite_eq_left hp]
    omega

end QuarticAndSexticTwistsMordell

