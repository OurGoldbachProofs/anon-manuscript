module
public import QuarticAndSexticTwistsMordell.QstThreeCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F]

def threeA (k s a b : F) : F := s * (a * (b ^ 2 + 3 * k) / (b ^ 2 - k))

def threeB (k s a b : F) : F := s ^ 3 * (b - 4 * k * (a ^ 3 + 2 * b) / (b ^ 2 - k))

omit [CharZero F] in
lemma threeLine {k s a b x y : F} (h : (threeModel k).Nonsingular x y)
    (hx : x ≠ 0) (hy : y = a * x + b) (hb : b ^ 2 - k ≠ 0) :
    threeY k s x y = threeA k s a b * threeX k s x + threeB k s a b := by
  have hh := threeEquation h
  rw [hy] at hh ⊢
  unfold threeY threeX threeA threeB
  generalize hz : b ^ 2 - k = z at hb ⊢
  field_simp
  rw [← hz]
  linear_combination (s ^ 3 * 4 * k * (a * x - 2 * b)) * hh

lemma threeLineVieta {k s a b x u z : F}
    (hh : x + u + z = a ^ 2) (hp : x * u + x * z + u * z = -2 * a * b)
    (hm : x * u * z = b ^ 2 - k) (hb : b ^ 2 - k ≠ 0) :
    threeX k s x + threeX k s u + threeX k s z = threeA k s a b ^ 2 ∧
    threeX k s x * threeX k s u + threeX k s x * threeX k s z +
      threeX k s u * threeX k s z = -2 * threeA k s a b * threeB k s a b := by
  have hne : x * u * z ≠ 0 := hm ▸ hb
  obtain ⟨⟨hx, hu⟩, hz⟩ := (mul_ne_zero_iff.trans (and_congr_left' mul_ne_zero_iff)).mp hne
  have hs₁ : (1 / x ^ 2 + 1 / u ^ 2 + 1 / z ^ 2) =
      ((-2 * a * b) ^ 2 - 2 * a ^ 2 * (b ^ 2 - k)) / (b ^ 2 - k) ^ 2 := by
    rw [← hp, ← hh, ← hm]
    field_simp
    ring
  have hs₂ : (1 / (x ^ 2 * u ^ 2) + 1 / (x ^ 2 * z ^ 2) + 1 / (u ^ 2 * z ^ 2)) =
      ((a ^ 2) ^ 2 - 2 * (-2 * a * b)) / (b ^ 2 - k) ^ 2 := by
    rw [← hp, ← hh, ← hm]
    field_simp
    ring
  have hs₃ : 1 / x + 1 / u + 1 / z = (-2 * a * b) / (b ^ 2 - k) := by
    rw [← hp, ← hm]
    field_simp
    ring
  have hX (r : F) (hr : r ≠ 0) : threeX k s r = s ^ 2 * (r + 4 * k * (1 / r ^ 2)) := by
    unfold threeX
    field_simp
  rw [hX x hx, hX u hu, hX z hz]
  constructor
  · rw [show s ^ 2 * (x + 4 * k * (1 / x ^ 2)) + s ^ 2 * (u + 4 * k * (1 / u ^ 2)) +
        s ^ 2 * (z + 4 * k * (1 / z ^ 2)) =
        s ^ 2 * ((x + u + z) + 4 * k * (1 / x ^ 2 + 1 / u ^ 2 + 1 / z ^ 2)) by ring,
      hh, hs₁, threeA]
    generalize hc : b ^ 2 - k = c at hb ⊢
    field_simp
    rw [← hc]
    ring
  · trans s ^ 4 * ((x * u + x * z + u * z) +
        4 * k * ((x + u + z) * (1 / x ^ 2 + 1 / u ^ 2 + 1 / z ^ 2) - (1 / x + 1 / u + 1 / z)) +
        16 * k ^ 2 * (1 / (x ^ 2 * u ^ 2) + 1 / (x ^ 2 * z ^ 2) + 1 / (u ^ 2 * z ^ 2)))
    · field_simp
      ring
    rw [hp, hh, hs₁, hs₂, hs₃, threeA, threeB]
    generalize hc : b ^ 2 - k = c at hb ⊢
    field_simp
    rw [← hc]
    ring

variable [DecidableEq F]

lemma threeLineSum {k a b x y u v z w : F} (hk : k ≠ 0)
    (h : (threeModel k).Nonsingular x y) (g : (threeModel k).Nonsingular u v)
    (f : (threeModel k).Nonsingular z w)
    (hy : y = a * x + b) (hv : v = a * u + b) (hw : w = a * z + b)
    (hh : x + u + z = a ^ 2) (hp : x * u + x * z + u * z = -2 * a * b) :
    Point.some x y h + Point.some u v g = -Point.some z w f := by
  have ha : x = u → 3 * x ^ 2 = 2 * y * a := by
    rintro rfl
    rw [hy]
    linear_combination 2 * x * hh - hp
  have ht : ¬(x = u ∧ y = (threeModel k).negY u v) := by
    rintro ⟨rfl, he⟩
    have hvy : v = y := hv.trans hy.symm
    rw [hvy] at he
    have hy' : y = 0 := by
      by_contra h'
      exact threeVertical h' he
    have hx := ha rfl
    rw [hy', mul_zero, zero_mul] at hx
    have hx' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num))
    have heq := threeEquation h
    rw [hx', hy'] at heq
    exact hk (by linear_combination -heq)
  have hsl : (threeModel k).slope x u y v = a := by
    by_cases hx : x = u
    · have hvy : v = y := by rw [hv, hy, hx]
      rw [slope_of_Y_ne hx (fun e => ht ⟨hx, e⟩)]
      have hy' : y ≠ 0 := by intro hy'; apply ht; simp [hx, hvy, hy', threeModel]
      simp [threeModel, negY, sub_neg_eq_add, ← two_mul]
      rw [div_eq_iff (mul_ne_zero (by norm_num) hy'), mul_comm a]
      exact ha hx
    · rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx), hy, hv]
      ring
  rw [Point.add_some ht, Point.neg_some, Point.some.injEq, hsl]
  have hx : (threeModel k).addX x u a = z := by simp [threeModel]; linear_combination -hh
  rw [addY, negAddY, hx, threeNeg, threeNeg, hy, hw]
  exact ⟨rfl, by ring⟩

end QuarticAndSexticTwistsMordell

