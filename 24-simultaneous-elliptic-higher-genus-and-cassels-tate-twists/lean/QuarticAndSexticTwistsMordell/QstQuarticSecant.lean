module

public import QuarticAndSexticTwistsMordell.QstQuarticMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

lemma qSecant {D x y u v a b : ℚ} (h : (qCurve D).Nonsingular x y)
    (k : (qCurve D).Nonsingular u v) (hd : x ≠ u)
    (hy : y = a * x + b) (hv : v = a * u + b) :
    ∃ h' : (qCurve D).Nonsingular (a ^ 2 - x - u) (-(a * (a ^ 2 - x - u) + b)),
      Point.some x y h + Point.some u v k = Point.some _ _ h' := by
  have ha : (qCurve D).slope x u y v = a := by
    rw [slope_of_X_ne hd, div_eq_iff (sub_ne_zero.mpr hd), hy, hv]
    ring1
  have hx : (qCurve D).addX x u ((qCurve D).slope x u y v) = a ^ 2 - x - u := by
    rw [ha]; simp [qCurve]
  have he : (qCurve D).addY x u y ((qCurve D).slope x u y v) = -(a * (a ^ 2 - x - u) + b) := by
    unfold addY negAddY
    rw [hx, ha, hy]
    simp [qCurve, negY]
    ring1
  rw [Point.add_of_X_ne hd]
  generalize_proofs h₂
  rw [hx, he] at h₂
  exact ⟨h₂, by rw [Point.some.injEq]; exact ⟨hx, he⟩⟩

lemma qVieta {D x u a b z : ℚ} (h : (a * x + b) ^ 2 = x * (x ^ 2 - D))
    (k : (a * u + b) ^ 2 = u * (u ^ 2 - D)) (hd : x ≠ u) (hz : z = a ^ 2 - x - u) :
    x * u + x * z + u * z = -D - 2 * a * b ∧ x * u * z = b ^ 2 := by
  subst z
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination h - k
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination u * h - x * k

lemma qTransformedLine {D s a b x y : ℚ} (h : (qCurve D).Nonsingular x y)
    (hx : x ≠ 0) (hy : y = a * x + b) (hb : b ≠ 0) :
    qY D s x y = s * (a + D / b) * qX D s x + s ^ 3 * (b - D * a ^ 2 / b) := by
  have he := qEquation h
  rw [hy] at he ⊢
  unfold qY qX
  field_simp
  linear_combination s ^ 3 * D * he

lemma qTransformedSum {D s a b x u z : ℚ} (he : x * u + x * z + u * z = -D - 2 * a * b)
    (hm : x * u * z = b ^ 2) (hz : z = a ^ 2 - x - u)
    (hx : x ≠ 0) (hu : u ≠ 0) (hn : z ≠ 0) (hb : b ≠ 0) :
    (s * (a + D / b)) ^ 2 - qX D s x - qX D s u = qX D s z := by
  have hh : 1 / x + 1 / u + 1 / z = (-D - 2 * a * b) / b ^ 2 := by
    rw [← hm, ← he]
    field_simp
    ring1
  have hX (r : ℚ) (hr : r ≠ 0) : qX D s r = s ^ 2 * (r - D * (1 / r)) := by
    unfold qX
    field_simp
  rw [hX x hx, hX u hu, hX z hn]
  have ha : (a + D / b) ^ 2 = a ^ 2 - D * (1 / x + 1 / u + 1 / z) := by
    rw [hh]
    field_simp
    ring1
  rw [mul_pow, ha]
  linear_combination -s ^ 2 * hz

lemma qSecantAdd {D E s x y u v : ℚ} (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (h : (qCurve D).Nonsingular x y) (k : (qCurve D).Nonsingular u v)
    (hx : x ≠ 0) (hu : u ≠ 0) (hd : x ≠ u) (hd' : qX D s x ≠ qX D s u) :
    qMap s hE he (Point.some x y h + Point.some u v k) =
      qMap s hE he (Point.some x y h) + qMap s hE he (Point.some u v k) := by
  let a := (y - v) / (x - u)
  let b := y - a * x
  let z := a ^ 2 - x - u
  have hy : y = a * x + b := by unfold b; ring
  have hv : v = a * u + b := by
    have ha : a * (x - u) = y - v := div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
    unfold b
    linarith
  obtain ⟨hp, hm⟩ := qVieta (a := a) (b := b) (D := D) (z := z)
    (by rw [← hy]; exact qEquation h) (by rw [← hv]; exact qEquation k) hd rfl
  have hb : b ≠ 0 := by
    intro h0
    have hz : z = 0 := by
      rw [h0, zero_pow (by decide), mul_eq_zero] at hm
      exact hm.resolve_left (mul_ne_zero hx hu)
    rw [hz, h0] at hp
    apply hd'
    rw [show D = -(x * u) by linarith]
    unfold qX
    field_simp
    ring1
  have hn : z ≠ 0 := fun h0 => pow_ne_zero 2 hb (by rw [← hm, h0, mul_zero])
  obtain ⟨h', e⟩ := qSecant h k hd hy hv
  obtain ⟨_, e'⟩ := qSecant (qImage hE he h hx) (qImage hE he k hu) hd'
    (qTransformedLine h hx hy hb) (qTransformedLine k hu hv hb)
  have hz := qTransformedSum (s := s) hp hm rfl hx hu hn hb
  rw [e, qMap, dite_eq_right hn, qMap, dite_eq_right hx, qMap, dite_eq_right hu,
    e', Point.some.injEq, hz]
  refine ⟨rfl, ?_⟩
  have hcol := qTransformedLine (s := s) h' hn (a := -a) (b := -b)
    (by change -(a * z + b) = -a * z + -b; ring) (neg_ne_zero.mpr hb)
  rw [hcol]; unfold z
  simp only [div_neg]
  ring1

end QuarticAndSexticTwistsMordell
