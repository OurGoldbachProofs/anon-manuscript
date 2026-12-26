import CondensedApex.UpperTriple

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {r s t R F h z U X W y A B C D L : ℝ}

lemma Triple.positive (H : Triple r s t R F) : 0 < charge t R :=
  div_pos (mul_pos (by norm_num) H.price.1) (by norm_num)

lemma Triple.medium (H : Triple r s t R F) (hz : R ≤ z) :
    base r z + bonus r s t R ≤ (line s z+3*line t (z/3))/4 := by
  unfold base bonus line
  unfold base line
  linarith only [mul_nonneg (sub_nonneg.mpr H.low) (sub_nonneg.mpr hz)]

lemma Triple.upper (H : Triple r s t R F) (hz : R ≤ z) :
    base r z + bonus r s t R - tariff t R*z ≤ line s z/4 := by
  have he : tariff t R*R = 3/4*line t (R/3) :=
    div_mul_cancel₀ _ H.pos.2.2.2.1.ne'
  unfold bonus base line
  unfold line at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr H.high) (sub_nonneg.mpr hz)]

lemma slope_pos (hr : 0 < r) : 0 < slope3 r := by unfold slope3; positivity

lemma tangent (hr : 0 < r) (hu : 0 < U) (hw : 0 ≤ W) :
    root W ≤ root U*(1-line r z) + root U*slope3 r/U*(W-U*(1-z)) := by
  have hp := root_pos hu
  have hq := root_nn hw
  have h : 3*r^2*root U^2*root W ≤ W+2*r^3*U := by
    linarith only [mul_nonneg (sq_nonneg (root W-r*root U))
      (show 0 ≤ root W+2*r*root U by positivity),
      congrArg (fun x => r^3*x) (root_cube hu.le),root_cube hw]
  unfold line slope3
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hp.le,
    congrArg (fun x => x*root W*r^2) (root_cube hu.le)]

def prize (r s t R z h : ℝ) :=
  base r z + (if 49/100 < h then bonus r s t R else 0) -
    (if 3/4 < h then tariff t R*z else 0)

def useRate (h : ℝ) : ℝ := if 3/4 < h then 1/4 else 1
def payout (r s t R z h U L : ℝ) := 4*root U*(1-prize r s t R z h+L*useRate h)

lemma Triple.regular (H : Triple r s t R F) (hu : 0 < U) (hz : R ≤ z) (hx : X = U*z)
    (h₀ : 0 ≤ A) (h₁ : 0 ≤ B) (h₂ : 0 ≤ C) (h₃ : 0 ≤ D)
    (hy : y ≤ 4) (ha : A+B+C+D ≤ 4*U-2*X) (hb : 4*(A-(U-X)) ≤ X*(4-y))
    (hl : 0 ≤ L) (hl' : 49/100 < h → (slope3 s-slope3 t)/4*z ≤ L)
    (hh : h ≤ 3/4) :
    root A+root B+root C+root D+root U*L*y ≤ payout r s t R z h U L := by
  have hp := root_pos hu
  have hr := H.pos.1
  have hs := H.pos.2.1
  have ht := H.pos.2.2.1
  have hw := sub_nonneg.mpr hy
  unfold payout prize useRate
  rw [ite_eq_right hh.not_gt,ite_eq_right hh.not_gt]
  rw [hx] at ha hb
  split_ifs with hk
  · have hf : root U*slope3 s/U*(A-U*(1-z)) +
        root U*slope3 t/U*(B-U*(1-z/3)) +
        root U*slope3 t/U*(C-U*(1-z/3)) +
        root U*slope3 t/U*(D-U*(1-z/3)) ≤ root U*L*(4-y) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ha (slope_pos ht).le,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr H.order.2),
        mul_le_mul_of_nonneg_right (hl' hk) (mul_nonneg hu.le hw)]
    linarith only [hf,tangent (z := z) hs hu h₀,tangent (z := z/3) ht hu h₁,
      tangent (z := z/3) ht hu h₂,tangent (z := z/3) ht hu h₃,
      mul_le_mul_of_nonneg_left (H.medium hz) hp.le]
  unfold base
  linarith only [tangent (z := z/2) hr hu h₀,tangent (z := z/2) hr hu h₁,
    tangent (z := z/2) hr hu h₂,tangent (z := z/2) hr hu h₃,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ root U*slope3 r/U by
      have := slope_pos hr; positivity),show 0 ≤ root U*L*(4-y) by positivity]

lemma Triple.rare (H : Triple r s t R F) (hu : 0 < U) (hz : R ≤ z) (hx : X = U*z)
    (h₀ : 0 ≤ A) (h₁ : 0 ≤ B) (ha : A+B = 2*U-X) (hb : B ≤ U) (hh : 3/4 < h) :
    root A+root B+root B+root B+root U*L*1 ≤ payout r s t R z h U L := by
  have hp := root_pos hu
  have hf := tangent (z := z) H.pos.2.1 hu h₀
  have hg := tangent (z := 0) zero_lt_one hu h₁
  have hk : slope3 1 = 1/3 := by norm_num [slope3]
  rw [line,hk] at hg
  rw [hx] at ha
  have ht : root U*slope3 s/U*(A-U*(1-z)) + 3*(root U*(1/3)/U*(B-U*(1-0))) ≤ 0 := by
    field_simp
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    linarith only [mul_nonneg (sub_nonneg.mpr H.order.1) (sub_nonneg.mpr hb),
      congrArg (fun x => slope3 s*x) ha]
  unfold payout prize useRate
  rw [ite_eq_left hh,ite_eq_left hh,ite_eq_left (show 49/100 < h by linarith only [hh])]
  linarith only [hf,hg,ht,mul_le_mul_of_nonneg_left (H.upper hz) hp.le]

end CondensedApex.Roll
