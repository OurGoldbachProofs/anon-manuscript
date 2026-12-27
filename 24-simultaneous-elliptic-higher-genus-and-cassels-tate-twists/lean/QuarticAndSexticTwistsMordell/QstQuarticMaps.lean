module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

def qCurve (D : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -D, 0⟩

lemma qEquation {D x y : ℚ} (h : (qCurve D).Nonsingular x y) :
    y ^ 2 = x * (x ^ 2 - D) := by
  have e := (equation_iff _ _).mp h.1
  simp [qCurve] at e
  linear_combination e

lemma qSmooth {D x y : ℚ} (hD : D ≠ 0) (h : y ^ 2 = x * (x ^ 2 - D)) :
    (qCurve D).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp [qCurve]
  constructor
  · linear_combination h
  by_cases hy : y = 0
  · subst y
    left
    intro e
    rw [zero_pow (by decide), eq_comm, mul_eq_zero] at h
    rcases h with rfl | h
    · apply hD
      linear_combination e
    · apply hD
      linarith
  · right
    exact fun e => hy (by linarith)

lemma qNonzero {D x y : ℚ} (h : (qCurve D).Nonsingular x y) (hy : y ≠ 0) :
    x ≠ 0 ∧ x ^ 2 - D ≠ 0 := by
  have e : x * (x ^ 2 - D) ≠ 0 := (qEquation h) ▸ pow_ne_zero 2 hy
  exact mul_ne_zero_iff.mp e

def qX (D s x : ℚ) := s ^ 2 * ((x ^ 2 - D) / x)
def qY (D s x y : ℚ) := s ^ 3 * (y * (x ^ 2 + D) / x ^ 2)

lemma qImage {D E s x y : ℚ} (hE : E ≠ 0) (he : E = -4 * D * s ^ 4)
    (h : (qCurve D).Nonsingular x y) (hx : x ≠ 0) :
    (qCurve E).Nonsingular (qX D s x) (qY D s x y) := by
  apply qSmooth hE
  unfold qX qY
  rw [he]
  field_simp
  simp only [qEquation h]
  ring

def qMap {D E : ℚ} (s : ℚ) (hE : E ≠ 0) (he : E = -4 * D * s ^ 4) :
    (qCurve D).Point → (qCurve E).Point
  | .zero => 0
  | .some x _ h => if hx : x = 0 then 0 else .some _ _ (qImage hE he h hx)

def qPhi {D : ℚ} (hD : D ≠ 0) : (qCurve D).Point → (qCurve (-4 * D)).Point :=
  qMap 1 (by simp [hD]) (by ring)

def qDual {D : ℚ} (hD : D ≠ 0) : (qCurve (-4 * D)).Point → (qCurve D).Point :=
  qMap (1 / 2) hD (by ring)

lemma qDoubleZero {D x y : ℚ} (h : (qCurve D).Nonsingular x y) (hy : y = 0) :
    2 • Point.some x y h = 0 := by
  rw [two_nsmul, Point.add_self_of_Y_eq]
  simp [qCurve, negY, hy]

def qDX (D x y : ℚ) := (x ^ 2 + D) ^ 2 / (4 * y ^ 2)
def qDY (D x y : ℚ) := (3 * x ^ 2 - D) / (2 * y) * (x - qDX D x y) - y

lemma qDouble {D x y : ℚ} (h : (qCurve D).Nonsingular x y) (hy : y ≠ 0) :
    ∃ h' : (qCurve D).Nonsingular (qDX D x y) (qDY D x y),
      2 • Point.some x y h = Point.some _ _ h' := by
  have hn : y ≠ (qCurve D).negY x y := by
    simp [qCurve, negY]
    exact fun e => hy (by linarith)
  have hs : (qCurve D).slope x x y y = (3 * x ^ 2 - D) / (2 * y) := by
    rw [slope_of_Y_ne rfl hn]
    simp [qCurve, negY, sub_eq_add_neg, two_mul]
  have hx : (qCurve D).addX x x ((qCurve D).slope x x y y) = qDX D x y := by
    rw [hs]
    simp [qCurve, qDX]
    field_simp
    rw [qEquation h]
    ring
  have he : (qCurve D).addY x x y ((qCurve D).slope x x y y) = qDY D x y := by
    unfold addY negAddY
    rw [hx, hs]
    simp [negY, qCurve, qDY]
    ring
  rw [two_nsmul, Point.add_self_of_Y_ne hn]
  generalize_proofs h₂
  rw [hx, he] at h₂
  exact ⟨h₂, by rw [Point.some.injEq]; exact ⟨hx, he⟩⟩

lemma qComposeCoords {D E s t x y : ℚ} (he : E = -4 * D * s ^ 4)
    (hs : s ≠ 0) (ht : t = 1 / (2 * s)) (h : (qCurve D).Nonsingular x y) (hy : y ≠ 0) :
    qX E t (qX D s x) = qDX D x y ∧
    qY E t (qX D s x) (qY D s x y) = qDY D x y := by
  obtain ⟨hx, hm⟩ := qNonzero h hy
  unfold qDY qDX qX qY
  rw [he, ht, qEquation h]
  constructor
  · field_simp
    ring
  · field_simp
    simp only [qEquation h]
    ring

lemma qCompose {D E s t : ℚ} (hD : D ≠ 0) (hE : E ≠ 0)
    (he : E = -4 * D * s ^ 4) (hd : D = -4 * E * t ^ 4)
    (hs : s ≠ 0) (ht : t = 1 / (2 * s)) (P : (qCurve D).Point) :
    qMap t hD hd (qMap s hE he P) = 2 • P := by
  cases P with
  | zero => change (0 : (qCurve D).Point) = 2 • (0 : (qCurve D).Point); simp
  | some x y h =>
    by_cases hy : y = 0
    · rw [qDoubleZero h hy]
      have hz := qEquation h
      rw [hy, zero_pow (by decide), eq_comm, mul_eq_zero] at hz
      by_cases hx : x = 0
      · simp [qMap, hx]
      · have hz' : qX D s x = 0 := by simp [qX, hz.resolve_left hx]
        simp [qMap, hx, hz']
    obtain ⟨hx, hm⟩ := qNonzero h hy
    have hz : qX D s x ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (div_ne_zero hm hx)
    obtain ⟨h₂, hP⟩ := qDouble h hy
    rw [hP, qMap, dite_eq_right hx, qMap, dite_eq_right hz, Point.some.injEq]
    exact qComposeCoords he hs ht h hy

theorem qDual_phi {D : ℚ} (hD : D ≠ 0) (P : (qCurve D).Point) :
    qDual hD (qPhi hD P) = 2 • P :=
  qCompose _ _ _ _ (by norm_num) (by norm_num) P

theorem qPhi_dual {D : ℚ} (hD : D ≠ 0) (P : (qCurve (-4 * D)).Point) :
    qPhi hD (qDual hD P) = 2 • P :=
  qCompose _ _ _ _ (by norm_num) (by norm_num) P

end QuarticAndSexticTwistsMordell
