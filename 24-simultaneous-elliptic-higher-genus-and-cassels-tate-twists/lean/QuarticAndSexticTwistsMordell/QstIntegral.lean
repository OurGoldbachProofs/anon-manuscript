module
public import QuarticAndSexticTwistsMordell.QstCensusList
public import QuarticAndSexticTwistsMordell.QstMinusSevenThue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma form24_slope {a b : ℤ} (ha : 91 ≤ a) (h : form24 a b ≤ 2) :
    100 * a < -381 * b := by
  let t := 381*b + 100*a
  by_contra! hn
  have ht : 0 ≤ t := by unfold t; omega
  have he : 381^3 * form24 a b =
      31182*a^3 + t*(30*t^2 + 4716*t*a + 334215*a^2) := by
    unfold t form24
    ring
  have hp : 0 ≤ t*(30*t^2 + 4716*t*a + 334215*a^2) :=
    mul_nonneg ht (by have : 0 ≤ a := (by omega); positivity)
  have hb := (show Odd 3 by decide).pow_le_pow.mpr ha
  linarith

lemma norm24_bound (B : ThueBound24) {a b : ℤ} (h : form24 a b = 2) :
    a^2 - 6*b^2 ≤ 8192 := by
  have hb := B a b h
  have hh : b^2 ≤ 31^2 := by nlinarith [sq_abs b, abs_nonneg b]
  by_cases hp : 91 ≤ a
  · have he := form24_slope hp h.le
    have hs := pow_le_pow_left₀ (by omega : 0 ≤ 100*a) he.le 2
    nlinarith
  by_cases hn : 91 ≤ -a
  · have he := form24_slope (b := -b) hn (by unfold form24 at *; linarith)
    have hs := pow_le_pow_left₀ (by omega : 0 ≤ 100*(-a)) he.le 2
    nlinarith
  have hi : -90 ≤ a := by omega
  have hj : a ≤ 90 := by omega
  nlinarith [sq_nonneg b]

theorem all24 (D : NormDescent24) (B : ThueBound24) (x y : ℤ) :
    y^2 = x^3 + 24 ↔ (x,y) ∈ censusTwentyFour := by
  refine ⟨fun h => ?_, censusValid.2.1 _⟩
  obtain ⟨a,b,hf,hx⟩ := D x y h
  exact (censusTwentyFourIff (hx.symm ▸ norm24_bound B hf)).mp h

lemma norm17_bound {a b : ℤ} (ha : |a| ≤ 29) (hb : |b| ≤ 26) :
    |a^2 + a*b - 4*b^2| ≤ 3458 := by
  have hm := mul_le_mul ha hb (abs_nonneg b) (by decide)
  rw [← abs_mul,abs_le] at hm
  have h₁ : a^2 ≤ 29^2 := by nlinarith [sq_abs a, abs_nonneg a]
  have h₂ : b^2 ≤ 26^2 := by nlinarith [sq_abs b, abs_nonneg b]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem all17 (D : NormDescent17) (B : ThueBounds17) (x y : ℤ) :
    y^2 = x^3 + 17 ↔ (x,y) ∈ censusSeventeen := by
  refine ⟨fun h => ?_, censusValid.1 _⟩
  obtain ⟨c,hc,a,b,hf,hx⟩ := D x y h
  obtain ⟨ha,hb⟩ := B c hc a b hf
  have ht : ∀ u ∈ forms17, |u.1| ≤ 2 := by decide
  have hn := mul_le_mul (ht c hc) (norm17_bound ha hb) (abs_nonneg _) (by decide)
  rw [← abs_mul, ← hx, abs_le] at hn
  exact (censusSeventeenIff (by omega : x ≤ 8192)).mp h

theorem allNeg7 (B : ThueBoundsNeg7) (x y : ℤ) :
    y^2 = x^3 + (-7) ↔ (x,y) ∈ censusMinusSeven := by
  refine ⟨fun h => ?_, censusValid.2.2 _⟩
  obtain ⟨a,b,ha,hx⟩ := m7Descent h
  obtain ⟨h₁,h₂⟩ := B a b ha
  have hm := mul_le_mul h₁ h₂ (abs_nonneg b) (by decide)
  rw [← abs_mul,abs_le] at hm
  have hw : m7Norm a b ≤ 28 := by
    unfold m7Norm
    nlinarith [sq_abs a,sq_abs b,abs_nonneg a,abs_nonneg b]
  exact (censusMinusSevenIff (by omega : x ≤ 8192)).mp h

end QuarticAndSexticTwistsMordell
