module
public import QuarticAndSexticTwistsMordell.QstKummer
public import QuarticAndSexticTwistsMordell.QstSigns
public import QuarticAndSexticTwistsMordell.QstSexticPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

def reducedDigits (a b m n : ℕ) : Prop :=
  a.Coprime b ∧ (10 : ℕ) ^ (m - 1) ≤ a ∧ a < 10 ^ m ∧ 10 ^ (n - 1) ≤ b ∧ b < 10 ^ n

def infiniteMordell (k : ℤ) (x y : ℚ) : Prop :=
  ∃ h : (sCurve k).Nonsingular x y, ¬IsOfFinAddOrder (Point.some x y h)

theorem point409 :
    reducedDigits 57410750692241 3639357444100 14 13 ∧
    reducedDigits 411716500293427684711 6942838589684011000 21 19 ∧
    infiniteMordell (-409) (57410750692241 / 3639357444100)
      (411716500293427684711 / 6942838589684011000) := by
  refine ⟨by unfold reducedDigits; decide +kernel, by unfold reducedDigits; decide +kernel,
    sNonsingular (by decide) (by norm_num), ?_⟩
  rw [sTorsion_iff (by decide)]
  norm_num

theorem point309 :
    reducedDigits 804304184905 2961209889 12 10 ∧
    reducedDigits 721318621439146402 161140158529713 18 15 ∧
    infiniteMordell (-309) (804304184905 / 2961209889)
      (721318621439146402 / 161140158529713) := by
  refine ⟨by unfold reducedDigits; decide +kernel, by unfold reducedDigits; decide +kernel,
    sNonsingular (by decide) (by norm_num), ?_⟩
  rw [sTorsion_iff (by decide)]
  norm_num

theorem point15_28 : infiniteMordell (-15) 4 7 ∧ infiniteMordell 28 2 6 := by
  constructor
  · refine ⟨sNonsingular (by decide) (by norm_num), ?_⟩
    rw [sTorsion_iff (by decide)]
    norm_num
  · refine ⟨sNonsingular (by decide) (by norm_num), ?_⟩
    rw [sTorsion_iff (by decide)]
    norm_num

theorem quartic136_point :
    ∃ h : (qCurve (-136)).Nonsingular 8 40, ¬IsOfFinAddOrder (Point.some 8 40 h) := by
  refine ⟨qSmooth (by norm_num) (by norm_num), ?_⟩
  rw [qTorsionTest (by norm_num)]
  norm_num

theorem factor_sign_insufficient :
    (-17 : ℤ).natAbs.primeFactors.card = (-113 : ℤ).natAbs.primeFactors.card ∧
    (-17 : ℤ) % 16 = (-113 : ℤ) % 16 ∧
    quarticSign (-17) = 1 ∧ quarticSign (-113) = 1 := by
  decide +kernel

end QuarticAndSexticTwistsMordell
