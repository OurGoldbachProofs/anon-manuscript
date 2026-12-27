module
public import QuarticAndSexticTwistsMordell.QstThreeMap
public import QuarticAndSexticTwistsMordell.QstSexticNormalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma threeCompose {k l s t : F} (hk : k ≠ 0) (hl : l ≠ 0)
    (he : l = -27 * k * s ^ 6) (hd : k = -27 * l * t ^ 6)
    (hs : s ≠ 0) (ht : t = 1 / (3 * s)) (P : (threeModel k).Point) :
    threeMap t hk hd (threeMap s hl he P) = 3 • P := by
  cases P with
  | zero =>
    change (0 : (threeModel k).Point) = 3 • (0 : (threeModel k).Point)
    simp
  | some x y h =>
    have hxy := threeEquation h
    by_cases hx : x = 0
    · have hz := (threeTorsion_field hk h).mpr (.inl ⟨hx, by rw [hxy, hx]; ring⟩)
      rw [hz, threeMap, dite_eq_left hx]
      rfl
    by_cases ha : x ^ 3 + 4 * k = 0
    · have hz := (threeTorsion_field hk h).mpr
        (.inr ⟨by linear_combination ha, by linear_combination hxy + ha⟩)
      have h₀ : threeX k s x = 0 := by simp [threeX, ha]
      rw [hz, threeMap, dite_eq_right hx, threeMap, dite_eq_left h₀]
    have h₀ : threeX k s x ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (div_ne_zero ha (pow_ne_zero _ hx))
    rw [threeMap, dite_eq_right hx, threeMap, dite_eq_right h₀, add_nsmul _ 2 1, one_smul]
    by_cases hy : y = 0
    · subst y
      have hy' : x ^ 3 = -k := by linear_combination -hxy
      rw [(threeTwoTorsion h).mpr ⟨rfl, hy'⟩, zero_add, Point.some.injEq]
      exact threeComposeVertical he hs ht hy' hx
    obtain ⟨u, v, hv, h₂, hu, hv'⟩ := threeDouble h hy
    have hxu : x ≠ u := by
      intro hh
      have h₁ := (sub_eq_self.mp (hu.symm.trans hh.symm))
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha)
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) h₁
    rw [h₂, add_comm, Point.add_of_X_ne hxu, Point.some.injEq, slope_of_X_ne hxu]
    obtain ⟨hX, hY⟩ := threeComposeOrdinary he hs ht hxy hx hy ha hu hv'
    simp only [threeModel, addX, addY, negY, negAddY, zero_mul, add_zero, sub_zero]
    exact ⟨hX, by rw [hY, hX]; ring⟩

theorem threeDual_phi {k : F} (hk : k ≠ 0) (P : (threeModel k).Point) :
    threeDual hk (threePhi hk P) = 3 • P :=
  threeCompose _ _ _ _ (by norm_num) (by norm_num) P

theorem threePhi_dual {k : F} (hk : k ≠ 0) (P : (threeModel (-27 * k)).Point) :
    threePhi hk (threeDual hk P) = 3 • P :=
  threeCompose _ _ _ _ (by norm_num) (by norm_num) P

def mordellPhi {k : ℤ} (hk : k ≠ 0) : (sCurve k).Point → (sCurve (-27 * k)).Point :=
  threeMap (k := (k : ℚ)) (l := ((-27 * k : ℤ) : ℚ)) 1
    (by exact_mod_cast mul_ne_zero (by decide : (-27 : ℤ) ≠ 0) hk) (by push_cast; ring)

def mordellDual {k : ℤ} (hk : k ≠ 0) : (sCurve (-27 * k)).Point → (sCurve k).Point :=
  threeMap (k := ((-27 * k : ℤ) : ℚ)) (l := (k : ℚ)) (1 / 3)
    (by exact_mod_cast hk) (by push_cast; ring)

theorem mordellDual_phi {k : ℤ} (hk : k ≠ 0) (P : (sCurve k).Point) :
    mordellDual hk (mordellPhi hk P) = 3 • P := by
  unfold mordellDual mordellPhi
  exact threeCompose (F := ℚ) (k := (k : ℚ)) (l := ((-27 * k : ℤ) : ℚ))
    (s := 1) (t := 1 / 3) _ _ _ _ (by norm_num) (by norm_num) P

theorem mordellPhi_dual {k : ℤ} (hk : k ≠ 0) (P : (sCurve (-27 * k)).Point) :
    mordellPhi hk (mordellDual hk P) = 3 • P := by
  unfold mordellDual mordellPhi
  exact threeCompose (F := ℚ) (k := ((-27 * k : ℤ) : ℚ)) (l := (k : ℚ))
    (s := 1 / 3) (t := 1) _ _ _ _ (by norm_num) (by norm_num) P

theorem mordellPhi_nonzero_kernel {k : ℤ} (hk : k ≠ 0) :
    (∃ P : (sCurve k).Point, P ≠ 0 ∧ mordellPhi hk P = 0) ↔ sSq k := by
  constructor
  · rintro ⟨P, hP, hp⟩
    cases P with
    | zero => exact (hP rfl).elim
    | some x y h =>
      by_cases hx : x = 0
      · exact sSq_of_x_zero (sEquation h) hx
      · simp [mordellPhi, threeMap, hx] at hp
  · rintro ⟨m, hm⟩
    have h : (sCurve k).Nonsingular 0 (m : ℚ) := sNonsingular hk (by simp [hm])
    exact ⟨Point.some 0 m h, Point.some_ne_zero h, by simp [mordellPhi, threeMap]; rfl⟩

end QuarticAndSexticTwistsMordell

