module
public import QuarticAndSexticTwistsMordell.QstSexticPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F]

def threeModel (k : F) : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, k⟩

lemma threeEquation {k x y : F} (h : (threeModel k).Nonsingular x y) :
    y ^ 2 = x ^ 3 + k := by
  simpa [equation_iff, threeModel] using h.1

lemma threeNeg {k x y : F} : (threeModel k).negY x y = -y := by
  simp [threeModel, negY]

variable [CharZero F]

lemma threeVertical {k x y : F} (hy : y ≠ 0) : y ≠ (threeModel k).negY x y := by
  rw [threeNeg]
  intro h
  apply hy
  exact (mul_eq_zero.mp (show 2 * y = 0 by linear_combination h)).resolve_left (by norm_num)

variable [DecidableEq F]

theorem threeTwoTorsion {k x y : F} (h : (threeModel k).Nonsingular x y) :
    2 • Point.some x y h = 0 ↔ y = 0 ∧ x ^ 3 = -k := by
  rw [two_nsmul]
  constructor
  · intro ht
    have hy : y = 0 := by
      by_contra hn
      rw [Point.add_self_of_Y_ne (threeVertical hn)] at ht
      exact Point.some_ne_zero _ ht
    have he := threeEquation h
    rw [hy] at he
    exact ⟨hy, by linear_combination -he⟩
  · rintro ⟨hy, _⟩
    exact Point.add_self_of_Y_eq (by rw [threeNeg, hy, neg_zero])

lemma threeDx {k x y : F} (h : (threeModel k).Nonsingular x y) (hy : y ≠ 0) :
    (threeModel k).addX x x ((threeModel k).slope x x y y) =
      x - 3 * x * (x ^ 3 + 4 * k) / (4 * y ^ 2) := by
  rw [slope_of_Y_ne rfl (threeVertical hy)]
  simp [threeModel, negY, sub_neg_eq_add, ← two_mul]
  field_simp
  rw [threeEquation h]
  ring

lemma threeDouble {k x y : F} (h : (threeModel k).Nonsingular x y) (hy : y ≠ 0) :
    ∃ u v : F, ∃ h' : (threeModel k).Nonsingular u v,
      2 • Point.some x y h = Point.some u v h' ∧
      u = x - 3 * x * (x ^ 3 + 4 * k) / (4 * y ^ 2) ∧
      v = 3 * x ^ 2 / (2 * y) * (x - u) - y := by
  rw [two_nsmul]
  refine ⟨_, _, _, Point.add_self_of_Y_ne (threeVertical hy), threeDx h hy, ?_⟩
  unfold addY negAddY
  rw [slope_of_Y_ne rfl (threeVertical hy)]
  simp [threeModel, negY, sub_neg_eq_add, ← two_mul]
  ring

/-- Geometric three-torsion over any field of characteristic zero. -/
theorem threeTorsion_field {k x y : F} (hk : k ≠ 0) (h : (threeModel k).Nonsingular x y) :
    3 • Point.some x y h = 0 ↔
      (x = 0 ∧ y ^ 2 = k) ∨ (x ^ 3 = -4 * k ∧ y ^ 2 = -3 * k) := by
  have he := threeEquation h
  by_cases hy : y = 0
  · have h2 := (threeTwoTorsion h).mpr ⟨hy, by rw [hy] at he; linear_combination -he⟩
    rw [add_nsmul _ 2 1, h2, one_smul, zero_add]
    simp [hy, hk, eq_comm]
  obtain ⟨u, v, hv, hd, hu, _⟩ := threeDouble h hy
  rw [add_nsmul _ 2 1, one_smul, hd, add_eq_zero_iff_eq_neg]
  have heq : u = x ↔ x = 0 ∨ x ^ 3 = -4 * k := by
    rw [hu, sub_eq_self]
    have hd' : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
    rw [div_eq_zero_iff]
    simp [hd', add_eq_zero_iff_eq_neg, neg_mul]
  constructor
  · intro h'
    have hx := heq.mp ((Point.X_eq_iff (h₁ := hv) (h₂ := h)).mpr (.inr h'))
    rcases hx with h₁ | h₂
    · exact .inl ⟨h₁, by rw [he, h₁]; ring⟩
    · exact .inr ⟨h₂, by rw [he, h₂]; ring⟩
  · intro h'
    have hx := heq.mpr (h'.imp And.left And.left)
    rcases (Point.X_eq_iff (h₁ := hv) (h₂ := h)).mp hx with h₁ | h₂
    · rw [two_nsmul, h₁] at hd
      exact (Point.some_ne_zero h (add_left_cancel (hd.trans (add_zero _).symm))).elim
    · exact h₂

end QuarticAndSexticTwistsMordell

