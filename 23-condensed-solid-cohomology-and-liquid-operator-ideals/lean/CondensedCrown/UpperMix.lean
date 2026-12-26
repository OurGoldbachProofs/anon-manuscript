import CondensedCrown.UpperActivation

/-! Two tangent inequalities for the same four choices of coefficient.
The weight of the second inequality depends on the column radius. -/
noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price
open CondensedFrontier.Price
open CondensedApex.Roll (line slope3 base bonus slope_pos tangent)

set_option maxRecDepth 5000

structure Ballot where
  r : ℝ
  s : ℝ
  t : ℝ
  x : ℝ
  H : ℝ
  F : ℝ

def Ballot.reward (b : Ballot) (z : ℝ) := bonus b.r b.s b.t z
def Ballot.deduct (b : Ballot) (z : ℝ) := 3/4*line b.t (z/3)
def Ballot.prize (b : Ballot) (z h : ℝ) :=
  base b.r z+turnOn h*b.reward z - (if b.x < h then b.deduct z else 0)
def Ballot.used (b : Ballot) (h : ℝ) : ℝ := if b.x < h then 1/4 else 1
def Ballot.payment (b : Ballot) (z h U L : ℝ) :=
  4*root U*(1-b.prize z h+L*b.used h)
def Ballot.active (b : Ballot) (z Y h : ℝ) := b.H*z*(3*h^4)/Y

structure Legal (b : Ballot) (R : ℝ) : Prop where
  pos : 0 < b.r ∧ 0 < b.s ∧ 0 < b.t ∧ 0 < b.H ∧ 0 < b.F
  zone : 65/100 ≤ b.x ∧ b.x ≤ 90/100
  order : slope3 b.s ≤ 1 ∧ slope3 b.t ≤ slope3 b.s
  difference : slope3 b.s - slope3 b.t ≤ 12*b.H*(545/1000)^4
  reward : 0 ≤ b.reward R ∧ 2*slope3 b.r ≤ slope3 b.s + slope3 b.t
  cover : 0 ≤ b.deduct R ∧ 3/4*b.H*R ≤ b.deduct R*(safe/(3*b.x^4))
  enough : affordable b.F b.H

variable {b : Ballot} {R U z h L Y : ℝ}

lemma Legal.coverage (B : Legal b R) (hz : 0 ≤ z) (hy : 0 < Y) (hy' : Y ≤ 1) :
    turnOn h*(slope3 b.s-slope3 b.t)/4*z ≤ b.active z Y h := by
  have hh := B.pos.2.2.2.1
  unfold Ballot.active
  refine le_trans ?_ (le_div_self (by positivity) hy hy')
  have hn := sub_nonneg.mpr B.order.2
  have ha := mul_le_mul_of_nonneg_right (turn_small h) (mul_nonneg hn hz)
  norm_num at ha
  linarith only [ha,mul_le_mul_of_nonneg_right B.difference
    (show 0 ≤ h^4*z by positivity)]

lemma Legal.regular (B : Legal b R) (hu : 0 < U) (ht : h ≤ b.x)
    (hh : 0 ≤ h) (hl' : turnOn h*(slope3 b.s-slope3 b.t)/4*z ≤ L)
    {A C D E X y : ℝ} (hx : X = U*z)
    (h₀ : 0 ≤ A) (h₁ : 0 ≤ C) (h₂ : 0 ≤ D) (h₃ : 0 ≤ E)
    (hy : y ≤ 4) (ha : A+C+D+E ≤ 4*U-2*X) (hb : 4*(A-(U-X)) ≤ X*(4-y)) :
    root A+root C+root D+root E+root U*L*y ≤ b.payment z h U L := by
  have hp := root_pos hu
  have hr := B.pos.1
  have hs := B.pos.2.1
  have hd := B.pos.2.2.1
  rw [hx] at ha hb
  have first : root A+root C+root D+root E ≤ 4*root U*(1-base b.r z) := by
    unfold base
    linarith only [tangent (z := z/2) hr hu h₀,tangent (z := z/2) hr hu h₁,
      tangent (z := z/2) hr hu h₂,tangent (z := z/2) hr hu h₃,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ root U*slope3 b.r/U by
        have := slope_pos hr; positivity)]
  have second : root A+root C+root D+root E ≤
      4*root U*(1-(line b.s z+3*line b.t (z/3))/4) +
        root U*(slope3 b.s-slope3 b.t)/4*z*(4-y) := by
    have hf : root U*slope3 b.s/U*(A-U*(1-z)) +
        root U*slope3 b.t/U*(C-U*(1-z/3)) +
        root U*slope3 b.t/U*(D-U*(1-z/3)) +
        root U*slope3 b.t/U*(E-U*(1-z/3)) ≤
        root U*(slope3 b.s-slope3 b.t)/4*z*(4-y) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ha (slope_pos hd).le,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr B.order.2)]
    linarith only [hf,tangent (z := z) hs hu h₀,tangent (z := z/3) hd hu h₁,
      tangent (z := z/3) hd hu h₂,tangent (z := z/3) hd hu h₃]
  unfold Ballot.payment Ballot.prize Ballot.used Ballot.reward bonus
  rw [ite_eq_right ht.not_gt,ite_eq_right ht.not_gt]
  have hk := turn_range h hh
  linarith only [mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hk.2),
    mul_le_mul_of_nonneg_left second hk.1,
    mul_le_mul_of_nonneg_right hl' (mul_nonneg hp.le (sub_nonneg.mpr hy))]

lemma Legal.rare (B : Legal b R) (hu : 0 < U) (ht : b.x < h)
    {A C X : ℝ} (hx : X = U*z) (h₀ : 0 ≤ A) (h₁ : 0 ≤ C) (ha : A+C = 2*U-X) (hb : C ≤ U) :
    root A+root C+root C+root C+root U*L*1 ≤ b.payment z h U L := by
  have hp := root_pos hu
  have hf := tangent (z := z) B.pos.2.1 hu h₀
  have hg := tangent (z := 0) zero_lt_one hu h₁
  rw [line,show slope3 1 = 1/3 by norm_num [slope3]] at hg
  rw [hx] at ha
  have hq : root U*slope3 b.s/U*(A-U*(1-z)) + 3*(root U*(1/3)/U*(C-U*(1-0))) ≤ 0 := by
    field_simp
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    linarith only [mul_nonneg (sub_nonneg.mpr B.order.1) (sub_nonneg.mpr hb),
      congrArg (fun x => slope3 b.s*x) ha]
  unfold Ballot.payment Ballot.prize Ballot.used Ballot.reward Ballot.deduct bonus turnOn
  rw [ite_eq_left ht,ite_eq_left ht,ite_eq_left (show 545/1000 < h by linarith only [ht,B.zone.1])]
  linarith only [hf,hg,hq]

end CondensedCrown.Cut
