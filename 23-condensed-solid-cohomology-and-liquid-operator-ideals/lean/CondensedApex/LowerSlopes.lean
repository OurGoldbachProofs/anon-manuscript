import CondensedFrontier.LowerFrame
import CondensedFrontier.LowerMajor

/-! Rational enclosures for the seven active prices and their first variations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

def leftEnd : ℝ := 176535448/10^8
def rightEnd : ℝ := 176535449/10^8
def window (a : ℝ) := leftEnd ≤ a ∧ a ≤ rightEnd
def F (a : ℝ) := a^2 + 3
def P (a : ℝ) := a^2 + 1
def splitCost (a : ℝ) := root (a^2 * F a) + root (F a) + root (2*P a) + root 4
def pivotCost (a : ℝ) := root (F a*F a) + 3*root 4

lemma enclosure {x : ℝ} (l h : ℝ) (hx : 0 ≤ x)
    (hl : l^3 ≤ x) (hh : x ≤ h^3) : l ≤ root x ∧ root x ≤ h :=
  ⟨(Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp (hl.trans_eq (root_cube hx).symm),
    (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp ((root_cube hx).le.trans hh)⟩

lemma bracket :
    splitCost leftEnd < pivotCost leftEnd ∧ pivotCost rightEnd < splitCost rightEnd := by
  have l : ∀ x t y : ℝ, 0 ≤ x → (t/10^11)^3 ≤ x → x ≤ (y/10^11)^3 →
      t/10^11 ≤ root x ∧ root x ≤ y/10^11 :=
    fun _ t y => enclosure (t/10^11) (y/10^11)
  have h₄ := l 4 158740105196 158740105197 (by norm_num) (by norm_num) (by norm_num)
  constructor
  · have hB := l (leftEnd^2*F leftEnd) 267129418299 267129418300 (by norm_num [F,leftEnd])
      (by norm_num [F,leftEnd]) (by norm_num [F,leftEnd])
    have hF := l (F leftEnd) 182880374505 182880374506 (by norm_num [F,leftEnd])
      (by norm_num [F,leftEnd]) (by norm_num [F,leftEnd])
    have hP := l (2*P leftEnd) 201922730307 201922730308 (by norm_num [P,leftEnd])
      (by norm_num [P,leftEnd]) (by norm_num [P,leftEnd])
    have hT := l (F leftEnd*F leftEnd) 334452313792 334452313793 (by norm_num [F,leftEnd])
      (by norm_num [F,leftEnd]) (by norm_num [F,leftEnd])
    unfold splitCost pivotCost
    linarith only [hB.2,hF.2,hP.2,hT.1,h₄.1]
  · have hB := l (rightEnd^2*F rightEnd) 267129419822 267129419823 (by norm_num [F,rightEnd])
      (by norm_num [F,rightEnd]) (by norm_num [F,rightEnd])
    have hF := l (F rightEnd) 182880374857 182880374858 (by norm_num [F,rightEnd])
      (by norm_num [F,rightEnd]) (by norm_num [F,rightEnd])
    have hP := l (2*P rightEnd) 201922730884 201922730885 (by norm_num [P,rightEnd])
      (by norm_num [P,rightEnd]) (by norm_num [P,rightEnd])
    have hT := l (F rightEnd*F rightEnd) 334452315079 334452315080 (by norm_num [F,rightEnd])
      (by norm_num [F,rightEnd]) (by norm_num [F,rightEnd])
    unfold splitCost pivotCost
    linarith only [hB.1,hF.1,hP.1,hT.2,h₄.2]

theorem meeting : ∃ a, window a ∧ splitCost a = pivotCost a := by
  let f a := splitCost a - pivotCost a
  have hf : Continuous f := by
    unfold f splitCost pivotCost F P root
    fun_prop (disch := intros; positivity)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc
    (show leftEnd ≤ rightEnd by norm_num [leftEnd,rightEnd]) hf.continuousOn
    (show 0 ∈ Set.Icc (f leftEnd) (f rightEnd) from
      ⟨sub_nonpos.mpr bracket.1.le,sub_nonneg.mpr bracket.2.le⟩)
  exact ⟨a,ha,sub_eq_zero.mp he⟩

def rowHead (a : ℝ) := 2*a*F a*CondensedFrontier.Lower.slope (a^2*F a)-2*P a*CondensedFrontier.Lower.slope (2*P a)-4*CondensedFrontier.Lower.slope 4
def colHead (a : ℝ) := 2*a^2*(a-1)*CondensedFrontier.Lower.slope (a^2*F a)+2*(a-1)*CondensedFrontier.Lower.slope (F a)
  +4*a*CondensedFrontier.Lower.slope (2*P a)-4*CondensedFrontier.Lower.slope 4
def rowTail (a : ℝ) := 2*F a*CondensedFrontier.Lower.slope (F a)-2*P a*CondensedFrontier.Lower.slope (2*P a)-4*CondensedFrontier.Lower.slope 4
def colTail (a : ℝ) := 4*CondensedFrontier.Lower.slope (2*P a)-4*CondensedFrontier.Lower.slope 4
def both (a : ℝ) := 2*F a*(a-1)*CondensedFrontier.Lower.slope (F a*F a)-8*CondensedFrontier.Lower.slope 4

lemma range_product {a b c d x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) : a*c ≤ x*y ∧ x*y ≤ b*d :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),mul_le_mul hx.2 hy.2 (hc.trans hy.1)
    ((ha.trans hx.1).trans hx.2)⟩

lemma slope_window {x A B : ℝ} (l h a b : ℝ) (hm : A ≤ x ∧ x ≤ B)
    (hp : 0 < A) (hl : 0 < l) (h₁ : l^3 ≤ A) (h₂ : B ≤ h^3)
    (hu : a ≤ (3*h^2)⁻¹) (hv : (3*l^2)⁻¹ ≤ b) :
    a ≤ CondensedFrontier.Lower.slope x ∧ CondensedFrontier.Lower.slope x ≤ b := by
  have hx := hp.trans_le hm.1
  obtain ⟨hl',hh⟩ := enclosure l h hx.le (h₁.trans hm.1) (hm.2.trans h₂)
  exact ⟨hu.trans (inv_anti₀ (by have := root_pos hx; positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nn hx.le) hh _) (by norm_num))),
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl.le hl' _) (by norm_num))).trans hv⟩

lemma parameter {a : ℝ} (ha : window a) : 1 ≤ a ∧ a ≤ 2 := by
  unfold window leftEnd rightEnd at ha
  constructor <;> linarith

structure Errors (a : ℝ) : Prop where
  row : |rowHead a + 193/1000| ≤ 1/1000
  col : |colHead a - 424/1000| ≤ 1/1000
  fst : |rowTail a - 17/1000| ≤ 1/1000
  snd : |colTail a + 202/1000| ≤ 1/1000
  common : |both a + 779/1000| ≤ 1/1000

lemma errors {a : ℝ} (ha : window a) : Errors a := by
  have h : 176535448/10^8 ≤ a ∧ a ≤ 176535449/10^8 := ha
  have hq := range_product (by norm_num) (by norm_num) h h
  rw [← sq a] at hq
  have hF : 61164764/10^7 ≤ F a ∧ F a ≤ 61164765/10^7 := by
    unfold F; constructor <;> linarith
  have hP : 41164764/10^7 ≤ P a ∧ P a ≤ 41164765/10^7 := by
    unfold P; constructor <;> linarith
  have hP₂ : 82329528/10^7 ≤ 2*P a ∧ 2*P a ≤ 82329530/10^7 := by
    constructor <;> linarith
  have hd : 76535448/10^8 ≤ a-1 ∧ a-1 ≤ 76535449/10^8 := by
    constructor <;> linarith
  have sB := slope_window (2671294/10^6) (2671295/10^6) (46712/10^6) (46713/10^6)
    (range_product (by norm_num) (by norm_num) hq hF)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sF := slope_window (1828803/10^6) (1828804/10^6) (99665/10^6) (99666/10^6)
    hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sP := slope_window (2019227/10^6) (2019228/10^6) (81753/10^6) (81755/10^6)
    hP₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sT := slope_window (3344523/10^6) (3344524/10^6) (29799/10^6) (29800/10^6)
    (range_product (by norm_num) (by norm_num) hF hF)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sQ := slope_window (1587401/10^6) (1587402/10^6) (132283/10^6) (132284/10^6)
    (show (4:ℝ) ≤ 4 ∧ (4:ℝ) ≤ 4 from ⟨le_rfl,le_rfl⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := range_product (by norm_num) (by norm_num)
    (range_product (by norm_num) (by norm_num) h hF) sB
  have h₂ := range_product (by norm_num) (by norm_num) hP sP
  have h₃ := range_product (by norm_num) (by norm_num)
    (range_product (by norm_num) (by norm_num) hq hd) sB
  have h₄ := range_product (by norm_num) (by norm_num) hd sF
  have h₅ := range_product (by norm_num) (by norm_num) h sP
  have h₆ := range_product (by norm_num) (by norm_num) hF sF
  have h₇ := range_product (by norm_num) (by norm_num)
    (range_product (by norm_num) (by norm_num) hF hd) sT
  constructor
  · unfold rowHead
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,sQ]
  · unfold colHead
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄,h₅,sQ]
  · unfold rowTail
    rw [abs_le]
    constructor <;> linarith only [h₆,h₂,sQ]
  · unfold colTail
    rw [abs_le]
    constructor <;> linarith only [sP,sQ]
  · unfold both
    rw [abs_le]
    constructor <;> linarith only [h₇,sQ]

end CondensedApex.Rigidity
