module

public import QuarticAndSexticTwistsMordell.QstQuarticSecant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

lemma qTransCoords {D x y : ℚ} (h : (qCurve D).Nonsingular x y)
    (h0 : (qCurve D).Nonsingular 0 0) (hx : x ≠ 0) :
    ∃ h' : (qCurve D).Nonsingular (-D / x) (D * y / x ^ 2),
      Point.some x y h + Point.some 0 0 h0 = Point.some _ _ h' := by
  obtain ⟨h', e⟩ := qSecant (a := y / x) (b := 0) h h0 hx
    (by rw [div_mul_cancel₀ _ hx, add_zero]) (by simp)
  have hu : (y / x) ^ 2 - x - 0 = -D / x := by
    rw [div_pow, qEquation h]
    field_simp
    ring
  have hv : -(y / x * (-D / x) + 0) = D * y / x ^ 2 := by field_simp; ring
  rw [hu, hv] at h'
  refine ⟨h', e.trans ?_⟩
  rw [Point.some.injEq, hu, hv]
  simp

lemma qTranslate {D E s : ℚ} (hD : D ≠ 0) (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (h0 : (qCurve D).Nonsingular 0 0) (P : (qCurve D).Point) :
    qMap s hE he (P + Point.some 0 0 h0) = qMap s hE he P := by
  cases P with
  | zero =>
    change qMap s hE he (0 + Point.some 0 0 h0) = 0
    rw [zero_add, qMap, dite_eq_left rfl]
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy := qEquation h
      rw [zero_mul, sq_eq_zero_iff] at hy
      subst y
      rw [← two_nsmul, qDoubleZero h rfl, qMap, dite_eq_left rfl]
      rfl
    obtain ⟨_, e⟩ := qTransCoords h h0 hx
    rw [e, qMap, dite_eq_right (div_ne_zero (neg_ne_zero.mpr hD) hx), qMap, dite_eq_right hx,
      Point.some.injEq]
    unfold qX qY
    constructor <;> field_simp <;> ring

lemma qMapNeg {D E s : ℚ} (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (P : (qCurve D).Point) :
    qMap s hE he (-P) = -qMap s hE he P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some, qMap, qMap]
    split
    · rfl
    · rw [Point.neg_some, Point.some.injEq]
      simp [qCurve, qY, negY, neg_div]

lemma qVerticalAdd {D E s x y v : ℚ} (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (hd : ∀ P, qMap s hE he (2 • P) = 2 • qMap s hE he P)
    (h : (qCurve D).Nonsingular x y) (k : (qCurve D).Nonsingular x v) :
    qMap s hE he (Point.some x y h + Point.some x v k) =
      qMap s hE he (Point.some x y h) + qMap s hE he (Point.some x v k) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((qEquation k).trans (qEquation h).symm) with rfl | hv
  · rw [← two_nsmul, hd, two_nsmul]
  · have hn : Point.some x v k = -Point.some x y h := by
      rw [Point.neg_some, Point.some.injEq]
      simp [qCurve, negY, hv]
    rw [hn, add_neg_cancel, qMapNeg, add_neg_cancel]
    rfl

lemma qMapAdd {D E s : ℚ} (hD : D ≠ 0) (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (hd : ∀ P, qMap s hE he (2 • P) = 2 • qMap s hE he P)
    (P Q : (qCurve D).Point) :
    qMap s hE he (P + Q) = qMap s hE he P + qMap s hE he Q := by
  have hzero : qMap s hE he 0 = 0 := rfl
  have h0 : (qCurve D).Nonsingular 0 0 := qSmooth hD (by simp)
  have hT : qMap s hE he (Point.some 0 0 h0) = 0 := by rw [qMap, dite_eq_left rfl]
  have ht := qTranslate hD hE he h0
  cases P with
  | zero =>
    change qMap s hE he (0 + Q) = qMap s hE he 0 + _
    rw [zero_add, hzero, zero_add]
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy := qEquation h
      rw [zero_mul, sq_eq_zero_iff] at hy
      subst y
      rw [add_comm, ht, hT, zero_add]
    cases Q with
    | zero =>
      change qMap s hE he (_ + 0) = _ + qMap s hE he 0
      rw [add_zero, hzero, add_zero]
    | some u v k =>
      by_cases hu : u = 0
      · subst u
        have hv := qEquation k
        rw [zero_mul, sq_eq_zero_iff] at hv
        subst v
        rw [ht, hT, add_zero]
      by_cases hxu : x = u
      · subst u
        exact qVerticalAdd hE he hd h k
      by_cases hi : qX D s x = qX D s u
      · have hs : s ≠ 0 := by intro h1; simp [h1] at he; exact hE he
        unfold qX at hi
        have hi' := mul_left_cancel₀ (pow_ne_zero _ hs) hi
        rw [div_eq_div_iff hx hu] at hi'
        have he' : -D / x = u := by
          rw [div_eq_iff hx]
          apply mul_left_cancel₀ (sub_ne_zero.mpr hxu)
          linear_combination -hi'
        obtain ⟨h', eq⟩ := qTransCoords h h0 hx
        have hv := qVerticalAdd hE he hd h' (v := v)
        rw [← ht (Point.some x y h + Point.some u v k), add_right_comm, ← ht (Point.some x y h), eq]
        subst u
        exact hv k
      exact qSecantAdd hE he h k hx hu hxu hi

theorem qPhiAdd {D : ℚ} (hD : D ≠ 0) (P Q : (qCurve D).Point) :
    qPhi hD (P + Q) = qPhi hD P + qPhi hD Q := by
  apply qMapAdd hD
  intro R
  exact (congrArg (qPhi hD) (qDual_phi hD R).symm).trans (qPhi_dual hD (qPhi hD R))

theorem qDualAdd {D : ℚ} (hD : D ≠ 0) (P Q : (qCurve (-4 * D)).Point) :
    qDual hD (P + Q) = qDual hD P + qDual hD Q := by
  apply qMapAdd (by simp [hD])
  intro R
  exact (congrArg (qDual hD) (qPhi_dual hD R).symm).trans (qDual_phi hD (qDual hD R))

def qPhiHom {D : ℚ} (hD : D ≠ 0) : (qCurve D).Point →+ (qCurve (-4 * D)).Point :=
  AddMonoidHom.mk' (qPhi hD) (qPhiAdd hD)

def qDualHom {D : ℚ} (hD : D ≠ 0) : (qCurve (-4 * D)).Point →+ (qCurve D).Point :=
  AddMonoidHom.mk' (qDual hD) (qDualAdd hD)

theorem qMapKernel {D E s : ℚ} (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (h0 : (qCurve D).Nonsingular 0 0) (P : (qCurve D).Point) :
    qMap s hE he P = 0 ↔ P = 0 ∨ P = Point.some 0 0 h0 := by
  cases P with
  | zero => exact iff_of_true rfl (Or.inl rfl)
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy := qEquation h
      rw [zero_mul, sq_eq_zero_iff] at hy
      subst y
      rw [qMap, dite_eq_left rfl]
      simp
    · rw [qMap, dite_eq_right hx, Point.some.injEq]
      simp [hx]

end QuarticAndSexticTwistsMordell
