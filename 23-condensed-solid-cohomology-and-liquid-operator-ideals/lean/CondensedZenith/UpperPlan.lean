import CondensedZenith.UpperDiscount
import CondensedZenith.UpperArcs

/-! Certificates valid over whole intervals of normalized widths and expenditures. -/
noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Roll (Triple base bonus tariff line slope3 tax charge contact chord_test)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 4500

structure Window where
  lo : ℝ
  hi : ℝ
  m : ℝ
  n : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  R : ℝ
  eps : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  k : ℝ

structure Rebate where
  slope : ℝ
  offset : ℝ
  extra : ℝ
  tax : ℝ
  fee : ℝ

def Rebate.gain (p : Rebate) (z : ℝ) := p.slope*z+p.offset
def Rebate.net (p : Rebate) (w z : ℝ) := p.gain z+p.extra-p.tax*z-p.fee*w

def Window.bound (W : Window) (w e : ℝ) :=
  2*W.c*(W.m*w+W.n-tax e)-W.c^2*((1-(2*W.k-W.k^2)/3)*w)

def Window.check (W : Window) (p : Rebate) (w e : ℝ) : Prop :=
  W.R ≤ W.bound w e ∧
    (1-4/5*p.gain W.R)*target e <
      W.b*proceeds (p.gain (W.bound w e)) (p.net w (W.bound w e)) W.a

def Window.side (W : Window) (p : Rebate) (w x : ℝ) : Prop :=
  contact ((1-W.k/3)*w) x (W.m*w+W.n) ∧ W.m*w+W.n-tax 0 ≤ 1879/1000*((1-W.k/3)*w) ∧
    W.check p w 0 ∧ W.check p w W.d

structure Valid (W : Window) (p : Rebate) : Prop where
  span : 0 < W.lo ∧ W.hi ≤ 135/1000 ∧ 0 < W.c ∧ 0 < W.R
  radius : 0 < W.a ∧ W.a ≤ 49/100 ∧ 0 < W.b ∧ W.b^5 ≤ W.a^6
  budget : allowance W.d ≤ W.eps
  domain : 0 ≤ p.slope ∧ 0 ≤ p.gain W.R ∧ p.gain (401/100*W.hi) ≤ 1/10
  increasing : 0 ≤ 33/4*(p.slope-p.tax) - 165/52*p.slope*W.a^2
  left : W.side p W.lo W.x
  right : W.side p W.hi W.y
  skew : 0 ≤ W.k ∧ W.k ≤ 1

def topFee (ε : ℝ) := 1-2/3*(3/4)^2+4*ε/(3/4)^2
def sevenRate (l c : ℝ) := (l-c)*(9991/10000)/(3*(35/64)*(3/4)^4)
def sparse (l c ε F : ℝ) : Rebate :=
  ⟨l,0,0,(l-c)*topFee ε+sevenRate l c*(1-35/64),F/7⟩
def dense (r s t R Q ε F : ℝ) : Rebate :=
  ⟨slope3 r/2,line r 0,Q*bonus r s t R,
    tariff t R*(topFee ε+30/100000)+charge t R/4,F/3⟩

def affordable (F H : ℝ) := 4 ≤ 27*F^2*(27/16)*(1-44/100000)^2*H
structure Seven (W : Window) (l c F : ℝ) : Prop where
  valid : Valid W (sparse l c W.eps F)
  low : SlopeOK (5/16) l W.R
  high : SlopeOK (15/64) c W.R
  cost : 0 < F ∧ c < l ∧ affordable F (sevenRate l c)
  spend : 88/100000 ≤ W.d
  flat : W.k = 0

structure Three (W : Window) (r s t F Q : ℝ) : Prop where
  valid : Valid W (dense r s t W.R Q W.eps F)
  triple : Triple r s t W.R F
  cost : affordable F (charge t W.R)
  width : Q ≤ 1-1105/1000*(49/100)^2-10*W.eps/(49/100)^2
  spend : 88/100000 - 222/1000*(W.lo/3)^2 ≤ W.d
  triangle : 802/100*(W.hi/3) ≤ W.R

def SevenBand (w : ℝ) := ∃ W : Window, W.lo ≤ w ∧ w ≤ W.hi ∧ ∃ l c F, Seven W l c F
def ThreeBand (u : ℝ) := ∃ W : Window, W.lo ≤ 3*u ∧ 3*u ≤ W.hi ∧ ∃ r s t F Q, Three W r s t F Q

end CondensedZenith.Cost
