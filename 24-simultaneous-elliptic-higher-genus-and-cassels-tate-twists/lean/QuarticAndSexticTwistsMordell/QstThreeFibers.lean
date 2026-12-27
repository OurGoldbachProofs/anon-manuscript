module
public import QuarticAndSexticTwistsMordell.QstThreeLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma threeZeroPair {k l s a b x y u v : F} (hk : k ≠ 0) (hl : l ≠ 0)
    (he : l = -27 * k * s ^ 6)
    (h : (threeModel k).Nonsingular x y) (g : (threeModel k).Nonsingular u v)
    (hy : y = a * x + b) (hv : v = a * u + b)
    (hh : x + u = a ^ 2) (hp : x * u = -2 * a * b) (hm : b ^ 2 = k) :
    threeMap s hl he (Point.some x y h) + threeMap s hl he (Point.some u v g) = 0 := by
  have hb : b ≠ 0 := by intro h'; apply hk; rw [← hm, h', zero_pow (by decide)]
  have hz : x * u = 0 → x = 0 ∧ u = 0 := by
    intro hz
    rw [hp] at hz
    have ha := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb)).resolve_left (by norm_num)
    rw [ha, zero_pow (by decide)] at hh
    rw [← hp] at hz
    rcases mul_eq_zero.mp hz with h₀ | h₀
    · exact ⟨h₀, by linear_combination hh - h₀⟩
    · exact ⟨by linear_combination hh - h₀, h₀⟩
  by_cases hn : x * u = 0
  · obtain ⟨hx, hu⟩ := hz hn
    rw [threeMap, dite_eq_left hx, threeMap, dite_eq_left hu, zero_add]
  obtain ⟨hx, hu⟩ := mul_ne_zero_iff.mp hn
  have ha : a ≠ 0 := by intro h₀; apply hn; rw [hp, h₀]; ring
  rw [threeMap, dite_eq_right hx, threeMap, dite_eq_right hu, add_eq_zero_iff_eq_neg,
    Point.neg_some, Point.some.injEq, threeNeg]
  constructor
  · have h₁ : (x * u) ^ 2 = 4 * k * (x + u) := by rw [hp, hh, ← hm]; ring
    unfold threeX
    field_simp
    linear_combination s ^ 2 * (x - u) * h₁
  · have h₂ : 1 / x ^ 2 + 1 / u ^ 2 = ((a ^ 2) ^ 2 - 2 * (-2 * a * b)) / (-2 * a * b) ^ 2 := by
      rw [← hp, ← hh]
      field_simp
      ring
    have h₃ : 1 / x ^ 3 + 1 / u ^ 3 =
        ((a ^ 2) ^ 3 - 3 * a ^ 2 * (-2 * a * b)) / (-2 * a * b) ^ 3 := by
      rw [← hp, ← hh]
      field_simp
      ring
    rw [← add_eq_zero_iff_eq_neg, hy, hv]
    trans s ^ 3 * (a * (x + u) + 2 * b -
        8 * k * (a * (1 / x ^ 2 + 1 / u ^ 2) + b * (1 / x ^ 3 + 1 / u ^ 3)))
    · unfold threeY
      field_simp
      ring
    rw [hh, h₂, h₃, ← hm]
    field_simp
    ring

lemma threeMappedLine {k l s a b x y u v z w : F} (hk : k ≠ 0) (hl : l ≠ 0)
    (he : l = -27 * k * s ^ 6)
    (h : (threeModel k).Nonsingular x y) (g : (threeModel k).Nonsingular u v)
    (f : (threeModel k).Nonsingular z w)
    (hy : y = a * x + b) (hv : v = a * u + b) (hw : w = a * z + b)
    (hh : x + u + z = a ^ 2) (hp : x * u + x * z + u * z = -2 * a * b)
    (hm : x * u * z = b ^ 2 - k) :
    threeMap s hl he (Point.some x y h) + threeMap s hl he (Point.some u v g) =
      -threeMap s hl he (Point.some z w f) := by
  by_cases hx : x = 0
  · rw [hx] at hh hp hm
    rw [threeMap, dite_eq_left hx, zero_add, ← add_eq_zero_iff_eq_neg]
    exact threeZeroPair hk hl he g f hv hw (by linear_combination hh)
      (by linear_combination hp) (by linear_combination -hm)
  by_cases hu : u = 0
  · rw [hu] at hh hp hm
    rw [add_comm, threeMap, dite_eq_left hu, zero_add, ← add_eq_zero_iff_eq_neg]
    exact threeZeroPair hk hl he h f hy hw (by linear_combination hh)
      (by linear_combination hp) (by linear_combination -hm)
  by_cases hz : z = 0
  · rw [hz] at hh hp hm
    have hm' := threeZeroPair hk hl he h g hy hv (by linear_combination hh)
      (by linear_combination hp) (by linear_combination -hm)
    rw [hm', threeMap, dite_eq_left hz, neg_zero]
  have hb : b ^ 2 - k ≠ 0 := by rw [← hm]; exact mul_ne_zero (mul_ne_zero hx hu) hz
  obtain ⟨h₁, h₂⟩ := threeLineVieta (s := s) hh hp hm hb
  rw [threeMap, dite_eq_right hx, threeMap, dite_eq_right hu, threeMap, dite_eq_right hz]
  exact threeLineSum hl _ _ _ (threeLine h hx hy hb) (threeLine g hu hv hb)
    (threeLine f hz hw hb) h₁ h₂

end QuarticAndSexticTwistsMordell

