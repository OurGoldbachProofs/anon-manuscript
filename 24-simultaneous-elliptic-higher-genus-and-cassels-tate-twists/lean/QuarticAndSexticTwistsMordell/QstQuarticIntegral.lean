module

public import QuarticAndSexticTwistsMordell.QstQuarticValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

/-- No fourth power of a nonunit divides the parameter. -/
def qFourthFree (D : ℤ) : Prop := ∀ a : ℤ, a ^ 4 ∣ D → IsUnit a

lemma qParamNe {D : ℤ} (hf : qFourthFree D) : (D : ℚ) ≠ 0 := by
  intro h
  have hz : D = 0 := by exact_mod_cast h
  have hu := hf 0 (by simp [hz])
  exact not_isUnit_zero hu

lemma qSquarefreeRoot {D : ℤ} (hf : qFourthFree D) :
    IsSquare D ↔ ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ D = (m : ℤ) ^ 2 := by
  constructor
  · rintro ⟨n, rfl⟩
    have hn : n ≠ 0 := by
      intro h
      exact qParamNe hf (by simp [h])
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, Int.squarefree_natAbs.mpr ?_, ?_⟩
    · rintro a ⟨z, hz⟩
      apply hf a
      exact ⟨z ^ 2, by rw [hz]; ring⟩
    · rw [Int.natAbs_sq, sq]
  · rintro ⟨m, _, _, rfl⟩
    exact ⟨m, sq _⟩

lemma qIntegralSq {x : ℚ} {d : ℤ} (h : x ^ 2 = d) : ∃ n : ℤ, (n : ℚ) = x := by
  have hI : IsIntegral ℤ x := IsIntegral.of_pow (n := 2) (by decide) (by
    rw [h]
    exact isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := d))
  exact IsIntegrallyClosed.isIntegral_iff.mp hI

lemma qOnlyFour {D : ℤ} (hf : qFourthFree D) {x y : ℚ}
    (h : (qCurve D).Nonsingular x y) (hp : x ^ 2 + D = 0) :
    D = -4 ∧ x = 2 ∧ (y = 4 ∨ y = -4) := by
  obtain ⟨n, hn⟩ := qIntegralSq (d := -D) (x := x) (by push_cast; linarith)
  have hx : x ≠ 0 := by
    intro h0
    exact qParamNe hf (by rw [h0] at hp; linarith)
  have he : (y / x) ^ 2 = 2 * x := by
    field_simp
    linear_combination qEquation h - x * hp
  obtain ⟨z, hz⟩ := qIntegralSq (d := 2 * n) (x := y / x) (by push_cast; rw [hn]; exact he)
  have hz' : z ^ 2 = 2 * n := by
    have h0 : (z : ℚ) ^ 2 = 2 * n := by rw [hz, he, hn]
    exact_mod_cast h0
  obtain ⟨m, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ z ^ 2 from ⟨n, hz'⟩)
  have hn' : n = 2 * m ^ 2 := by linarith
  have hD : D = -4 * m ^ 4 := by
    rw [← hn, hn'] at hp
    push_cast at hp
    have h0 : (D : ℚ) = -4 * (m : ℚ) ^ 4 := by linarith
    exact_mod_cast h0
  have hu := hf m ⟨-4, hD.trans (mul_comm _ _)⟩
  have h1 : m ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hu with hm | hm <;> norm_num [hm]
  have h2 : x = 2 := by rw [← hn, hn', h1]; norm_num
  have h3 : D = -4 := by rw [hD, show m ^ 4 = (m ^ 2) ^ 2 by ring, h1]; norm_num
  refine ⟨h3, h2, ?_⟩
  have h4 := qEquation h
  rw [h2, h3] at h4
  norm_num at h4
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (show y ^ 2 = 4 ^ 2 by linarith)

lemma qFullList {D : ℤ} (hf : qFourthFree D) {x y : ℚ}
    (h : (qCurve D).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔
      (y = 0 ∧ (x = 0 ∨ x ^ 2 = D)) ∨
      (D = -4 ∧ x = 2 ∧ (y = 4 ∨ y = -4)) := by
  rw [qTorsionTest (qParamNe hf)]
  constructor
  · rintro (hy | hp)
    · have he := qEquation h
      rw [hy, zero_pow (by decide), eq_comm, mul_eq_zero, sub_eq_zero] at he
      exact Or.inl ⟨hy, he⟩
    · exact Or.inr (qOnlyFour hf h hp)
  · rintro (⟨hy, _⟩ | ⟨hD, hx, _⟩)
    · exact Or.inl hy
    · right
      norm_num [hD, hx]

end QuarticAndSexticTwistsMordell
