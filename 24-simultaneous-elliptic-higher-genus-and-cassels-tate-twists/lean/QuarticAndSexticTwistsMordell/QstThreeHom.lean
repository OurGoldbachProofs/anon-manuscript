module
public import QuarticAndSexticTwistsMordell.QstThreeFibers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma threeSourceSlope {k x y u v : F} (h : (threeModel k).Nonsingular x y)
    (g : (threeModel k).Nonsingular u v) (ht : ¬(x = u ∧ y = (threeModel k).negY u v)) :
    ∃ a b : F, y = a * x + b ∧ v = a * u + b ∧
      (x = u → 3 * x ^ 2 = 2 * y * a) := by
  by_cases he : x = u
  · subst u
    have hv : y = v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((threeEquation h).trans (threeEquation g).symm)
        with hv | hv
      · exact hv
      · exact (ht ⟨rfl, by rw [threeNeg, hv]⟩).elim
    subst v
    have hy : y ≠ 0 := by intro h'; apply ht; rw [threeNeg, h', neg_zero]; exact ⟨rfl, rfl⟩
    let a := 3 * x ^ 2 / (2 * y)
    refine ⟨a, y - a * x, by ring, by ring, fun _ => ?_⟩
    unfold a
    field_simp
  · let a := (y - v) / (x - u)
    have ha : a * (x - u) = y - v := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    exact ⟨a, y - a * x, by ring, by linear_combination ha, fun he' => (he he').elim⟩

lemma threeMapNeg {k l s : F} (hl : l ≠ 0) (he : l = -27 * k * s ^ 6)
    (P : (threeModel k).Point) : threeMap s hl he (-P) = -threeMap s hl he P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some, threeMap, threeMap]
    split
    · exact neg_zero.symm
    rw [Point.neg_some, Point.some.injEq, threeNeg, threeNeg]
    exact ⟨rfl, by unfold threeY; ring⟩

lemma threeAddSome {k l s x y u v : F} (hk : k ≠ 0) (hl : l ≠ 0) (he : l = -27 * k * s ^ 6)
    (h : (threeModel k).Nonsingular x y) (g : (threeModel k).Nonsingular u v)
    (ht : ¬(x = u ∧ y = (threeModel k).negY u v)) :
    threeMap s hl he (Point.some x y h + Point.some u v g) =
      threeMap s hl he (Point.some x y h) + threeMap s hl he (Point.some u v g) := by
  obtain ⟨a, b, hy, hv, ha⟩ := threeSourceSlope h g ht
  let z := a ^ 2 - x - u
  have hh : x + u + z = a ^ 2 := by unfold z; ring
  have h₁ := threeEquation h
  have h₂ := threeEquation g
  rw [hy] at h₁
  rw [hv] at h₂
  have hp : x * u + x * z + u * z = -2 * a * b := by
    unfold z
    by_cases hx : x = u
    · have ht' := ha hx
      rw [hy] at ht'
      rw [← hx]
      linear_combination -ht'
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      linear_combination h₁ - h₂
  have hm : x * u * z = b ^ 2 - k := by
    unfold z at hp ⊢
    linear_combination x * hp - h₁
  have f : (threeModel k).Nonsingular z (a * z + b) := by
    apply threeSmooth hk
    linear_combination -z ^ 2 * hh + z * hp - hm
  rw [threeLineSum hk h g f hy hv rfl hh hp, threeMapNeg]
  exact (threeMappedLine hk hl he h g f hy hv rfl hh hp hm).symm

theorem threeMapAdd {k l s : F} (hk : k ≠ 0) (hl : l ≠ 0) (he : l = -27 * k * s ^ 6)
    (P Q : (threeModel k).Point) : threeMap s hl he (P + Q) = threeMap s hl he P + threeMap s hl he Q := by
  have h₀ : threeMap s hl he 0 = 0 := rfl
  cases P with
  | zero => rw [← Point.zero_def, zero_add, h₀, zero_add]
  | some x y h =>
    cases Q with
    | zero => rw [← Point.zero_def, add_zero, h₀, add_zero]
    | some u v g =>
      by_cases ht : x = u ∧ y = (threeModel k).negY u v
      · have hn : Point.some x y h = -Point.some u v g := by
          rw [Point.neg_some, Point.some.injEq]; exact ht
        rw [hn, neg_add_cancel, h₀, threeMapNeg, neg_add_cancel]
      · exact threeAddSome hk hl he h g ht

def threePhiHom {k : F} (hk : k ≠ 0) : (threeModel k).Point →+ (threeModel (-27 * k)).Point :=
  AddMonoidHom.mk' (threePhi hk) (threeMapAdd hk _ _)

def threeDualHom {k : F} (hk : k ≠ 0) : (threeModel (-27 * k)).Point →+ (threeModel k).Point :=
  AddMonoidHom.mk' (threeDual hk) (threeMapAdd (by simp [hk]) hk _)

def mordellPhiHom {k : ℤ} (hk : k ≠ 0) : (sCurve k).Point →+ (sCurve (-27 * k)).Point :=
  AddMonoidHom.mk' (mordellPhi hk) (threeMapAdd (k := (k : ℚ)) (l := ((-27 * k : ℤ) : ℚ))
    (s := 1) (by exact_mod_cast hk) _ _)

def mordellDualHom {k : ℤ} (hk : k ≠ 0) : (sCurve (-27 * k)).Point →+ (sCurve k).Point :=
  AddMonoidHom.mk' (mordellDual hk) (threeMapAdd (k := ((-27 * k : ℤ) : ℚ)) (l := (k : ℚ))
    (s := 1 / 3) (by exact_mod_cast mul_ne_zero (by decide : (-27 : ℤ) ≠ 0) hk) _ _)

end QuarticAndSexticTwistsMordell

