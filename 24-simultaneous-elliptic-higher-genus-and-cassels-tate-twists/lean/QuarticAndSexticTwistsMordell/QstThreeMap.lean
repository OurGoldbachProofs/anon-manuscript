module
public import QuarticAndSexticTwistsMordell.QstThreeField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F]

lemma threeSmooth {k x y : F} (hk : k ≠ 0) (h : y ^ 2 = x ^ 3 + k) :
    (threeModel k).Nonsingular x y := by
  rw [nonsingular_iff]
  constructor
  · simpa [equation_iff, threeModel] using h
  · by_cases hx : x = 0
    · right
      exact threeVertical (k := k) (x := x) (y := y)
        (fun hy => hk (by rw [hx, hy] at h; linear_combination -h))
    · left
      simpa [threeModel, eq_comm] using (mul_ne_zero (show (3 : F) ≠ 0 by norm_num) (pow_ne_zero 2 hx))

def threeX (k s x : F) : F := s ^ 2 * ((x ^ 3 + 4 * k) / x ^ 2)
def threeY (k s x y : F) : F := s ^ 3 * (y * (x ^ 3 - 8 * k) / x ^ 3)

lemma threeImage {k l s x y : F} (hl : l ≠ 0) (he : l = -27 * k * s ^ 6)
    (h : (threeModel k).Nonsingular x y) (hx : x ≠ 0) :
    (threeModel l).Nonsingular (threeX k s x) (threeY k s x y) := by
  apply threeSmooth hl
  unfold threeX threeY
  rw [he]
  field_simp
  rw [threeEquation h]
  ring

variable [DecidableEq F]

def threeMap {k l : F} (s : F) (hl : l ≠ 0) (he : l = -27 * k * s ^ 6) :
    (threeModel k).Point → (threeModel l).Point
  | .zero => 0
  | .some x _ h => if hx : x = 0 then 0 else .some _ _ (threeImage hl he h hx)

def threePhi {k : F} (hk : k ≠ 0) : (threeModel k).Point → (threeModel (-27 * k)).Point :=
  threeMap 1 (by simp [hk]) (by ring)

def threeDual {k : F} (hk : k ≠ 0) : (threeModel (-27 * k)).Point → (threeModel k).Point :=
  threeMap (1 / 3) hk (by ring)

theorem threePhi_kernel {k : F} (hk : k ≠ 0) (P : (threeModel k).Point) :
    threePhi hk P = 0 ↔ P = 0 ∨ ∃ y : F, ∃ h : (threeModel k).Nonsingular 0 y,
      y ^ 2 = k ∧ P = Point.some 0 y h := by
  cases P with
  | zero => exact iff_of_true rfl (.inl rfl)
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy := threeEquation h
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at hy
      exact iff_of_true (by simp [threePhi, threeMap]) (.inr ⟨y, h, hy, rfl⟩)
    · simp [threePhi, threeMap, hx, Point.some.injEq]

theorem threePhi_nonzero_kernel {k : F} (hk : k ≠ 0) :
    (∃ P : (threeModel k).Point, P ≠ 0 ∧ threePhi hk P = 0) ↔ ∃ y : F, y ^ 2 = k := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨y, _, hy, _⟩ := ((threePhi_kernel hk P).mp h).resolve_left hP
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    have h : (threeModel k).Nonsingular 0 y := threeSmooth hk (by rw [hy]; ring)
    exact ⟨Point.some 0 y h, Point.some_ne_zero h, (threePhi_kernel hk _).mpr (.inr ⟨y, h, hy, rfl⟩)⟩

omit [DecidableEq F] in
lemma threeComposeOrdinary {k l s t x y u v : F} (he : l = -27 * k * s ^ 6)
    (hs : s ≠ 0) (ht : t = 1 / (3 * s)) (h : y ^ 2 = x ^ 3 + k)
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : x ^ 3 + 4 * k ≠ 0)
    (hu : u = x - 3 * x * (x ^ 3 + 4 * k) / (4 * y ^ 2))
    (hv : v = 3 * x ^ 2 / (2 * y) * (x - u) - y) :
    threeX l t (threeX k s x) = ((y - v) / (x - u)) ^ 2 - x - u ∧
    threeY l t (threeX k s x) (threeY k s x y) =
      (y - v) / (x - u) * (x - threeX l t (threeX k s x)) - y := by
  have hg : (y - v) / (x - u) =
      8 * y ^ 3 / (3 * x * (x ^ 3 + 4 * k)) - 3 * x ^ 2 / (2 * y) := by
    rw [hv, hu, sub_sub_cancel]
    field_simp
    ring
  rw [hg, hu, he, ht]
  unfold threeX threeY
  have hk : k = y ^ 2 - x ^ 3 := by linear_combination -h
  constructor
  · field_simp [ha]
    rw [hk]
    ring
  · generalize hz : x ^ 3 + 4 * k = z at ha ⊢
    field_simp
    rw [← hz]
    rw [hk]
    ring

omit [DecidableEq F] in
lemma threeComposeVertical {k l s t x : F} (he : l = -27 * k * s ^ 6)
    (hs : s ≠ 0) (ht : t = 1 / (3 * s)) (h : x ^ 3 = -k)
    (hx : x ≠ 0) : threeX l t (threeX k s x) = x ∧
      threeY l t (threeX k s x) (threeY k s x 0) = 0 := by
  have hk : k = -x ^ 3 := by linear_combination h
  have hx' : threeX k s x = -3 * s ^ 2 * x := by
    rw [threeX, hk]
    field_simp
    ring
  rw [hx', he, ht, hk]
  constructor
  · unfold threeX
    field_simp
    ring
  · simp [threeY]

end QuarticAndSexticTwistsMordell

