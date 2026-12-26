import CondensedCrown.UpperDiscount
import CondensedCrown.UpperSupport
import CondensedCrown.UpperMix

/-! A price is affine in the row mass and in the expenditure of the opposite
axis separately. A witness supplies one supporting line per corner. -/
noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3)
open CondensedApex.Scale (SlopeOK)

structure Rate where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  g : ℝ
  f : ℝ
  x : ℝ
  v : ℝ

def Rate.gain (p : Rate) (z : ℝ) := p.a*z+p.b
def Rate.net (p : Rate) (w z D : ℝ) := p.c*z+p.d - (p.g*z+p.f)*columnFee p.x D-p.v*w

def sevenRate (l c : ℝ) := (l-c)*safe/(3*(35/64)*(3/4)^4)
def sparse (l c F : ℝ) : Rate :=
  ⟨l,0,l-sevenRate l c*(1-35/64),0,l-c,0,3/4,F/7⟩
def dense (b : Ballot) : Rate :=
  ⟨slope3 b.r/2,line b.r 0,
    (1-794/1000)*slope3 b.r/2 + 794/1000*(slope3 b.s+slope3 b.t)/4 - b.H/4,
    (1-794/1000)*line b.r 0 + 794/1000*(line b.s 0+3*line b.t 0)/4,
    slope3 b.t/4,3/4*line b.t 0,b.x,b.F/3⟩

structure Band where
  lo : ℝ
  hi : ℝ
  R : ℝ
  D : ℝ
  a : ℝ
  b : ℝ

def Band.test (W : Band) (p : Rate) (w e z D : ℝ) : Prop :=
  (1-816/1000*p.gain W.R)*target e D < W.b*proceeds (p.gain z) (p.net w z D) W.a

def Band.corner (W : Band) (p : Rate) (w e : ℝ) : Prop :=
  ∃ z x : ℝ, W.R ≤ z ∧ z ≤ 326112/1000000 + 93568/100000*w ∧ z ≤ 4*w*(98/100)^6 ∧
    Contact w e z x ∧ W.test p w e z 0 ∧ W.test p w e z W.D

structure Good (W : Band) (p : Rate) : Prop where
  span : 44/1000 ≤ W.lo ∧ W.hi ≤ 161/1000 ∧ 0 < W.R
  radius : 0 < W.a ∧ W.a ≤ 1/4 ∧ 0 < W.b ∧ W.b^5 ≤ W.a^6
  domain : 0 ≤ p.a ∧ 0 ≤ p.gain W.R ∧ p.gain W.R ≤ 11/100 ∧ p.gain (4012/1000*W.hi) ≤ 12/100
  monotone : 0 ≤ p.g ∧ 0 ≤ highGain*(p.c-p.g*columnFee p.x W.D) - lowGain*p.a*W.a^2
  left : W.corner p W.lo 0 ∧ W.corner p W.lo (75/100000)
  right : W.corner p W.hi 0 ∧ W.corner p W.hi (75/100000)

structure Seven (W : Band) (l c F : ℝ) : Prop where
  good : Good W (sparse l c F)
  low : SlopeOK (5/16) l W.R
  high : SlopeOK (15/64) c W.R
  cost : 0 < F ∧ c < l ∧ affordable F (sevenRate l c)
  spend : 1189/1000000 ≤ W.D

structure Three (W : Band) (b : Ballot) : Prop where
  good : Good W (dense b)
  legal : Legal b W.R
  spend : 1189/1000000 - 22195/100000*(W.lo/3)^2 ≤ W.D
  triangle : 8024/1000*(W.hi/3) ≤ W.R
  radius : W.a ≤ 1/5

def SevenBand (w : ℝ) := ∃ W : Band, W.lo ≤ w ∧ w ≤ W.hi ∧ ∃ l c F, Seven W l c F
def ThreeBand (u : ℝ) := ∃ W : Band, W.lo ≤ 3*u ∧ 3*u ≤ W.hi ∧ ∃ b, Three W b

end CondensedCrown.Cut
