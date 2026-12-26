import CondensedApex.UpperScale

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

def marginal (l c : ℝ) := (l-c)*(1-24/100000)/(3*(35/64)*(3/4)^4)
def fixed (l c H : ℝ) := l*(1-H)-marginal l c*(1-35/64)-
    (l-c)*(1-2/3*(3/4)^2+4*(511/1000000)/(3/4)^2)

/-- A cubic test for each of the two actual residual prices. -/
def SlopeOK (g l R : ℝ) :=
  0 < l ∧ l ≤ 1 ∧ 1-g*R ≤ (1-l*R)^3

structure Terms (m R l c H t : ℝ) : Prop where
  mpos : 0 < m
  bound : m ≤ 18/10
  Rpos : 0 < R
  Rle : R ≤ 1
  scale : 0 < t
  small : t ≤ 3/4
  low : SlopeOK (5/16) l R
  high : SlopeOK (15/64) c R
  slope : c < l
  leverage : l*R ≤ 1/10
  discount : 0 < fixed l c H
  split : 4 ≤ 27*(fixed l c H)^2*marginal l c*(1-12/100000)^2*(27/16)*(7*m^2)^2
  saving : (482/1000000)^5 < (12*(l*R)*(2/3*H-2/7*t^2))^5*t^7

def Menu (w : ℝ) : Prop :=
  ∃ m R l c H t, R ≤ w*m^2 ∧ Terms m R l c H t ∧
    ∀ x : ℝ, 65/100 ≤ x → x ≤ 97/100 → m*w+245/100000 ≤ shape w x

lemma segment {a b w m H t l c x y : ℝ} (hw : a ≤ w) (hw' : w ≤ b)
    (h₀ : 0 ≤ a) (hB : Terms m (a*m^2) l c H t) (ha : Tilt a x m) (hb : Tilt b y m) : Menu w := by
  refine ⟨m,a*m^2,l,c,H,t,mul_le_mul_of_nonneg_right hw (sq_nonneg _),hB,?_⟩
  intro z hz hz'
  have he := endpoint ha h₀ hz hz'
  have hf := endpoint hb (h₀.trans (hw.trans hw')) hz hz'
  unfold shape at he hf ⊢
  linarith only [affine_pair (y := 2*z^3-m)
    (z := (1+z+z^2)*(1-3*z/2+z^3/2)-245/100000)
    hw hw' (by linarith only [he]) (by linarith only [hf])]

theorem supply {w : ℝ} (h : 7/100 ≤ w) (h' : w ≤ 1628/10000) : Menu w := by
  rcases le_total w (1150/10000) with hr|h0
  · apply segment (m := 176043/100000) (H := 57461/1000000) (t := 235/1000)
      (l := 1066134/10000000) (c := 794878/10000000)
      (x := 95336907/100000000) (y := 92349718/100000000) h hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [CondensedFrontier.Price.Tilt,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1400/10000) with hr|h1
  · apply segment (m := 171989/100000) (H := 41710/1000000) (t := 200/1000)
      (l := 1080925/10000000) (c := 802984/10000000)
      (x := 92349718/100000000) (y := 90696766/100000000) h0 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [CondensedFrontier.Price.Tilt,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1550/10000) with hr|h2
  · apply segment (m := 169550/100000) (H := 30868/1000000) (t := 172/1000)
      (l := 1088669/10000000) (c := 807188/10000000)
      (x := 90696766/100000000) (y := 89707950/100000000) h1 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [CondensedFrontier.Price.Tilt,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1600/10000) with hr|h3
  · apply segment (m := 168739/100000) (H := 28889/1000000) (t := 167/1000)
      (l := 1093598/10000000) (c := 809850/10000000)
      (x := 89707950/100000000) (y := 89378902/100000000) h2 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [CondensedFrontier.Price.Tilt,shape,CondensedFrontier.Price.slope]
  apply segment (m := 168285/100000) (H := 26850/1000000) (t := 161/1000)
    (l := 1095108/10000000) (c := 810663/10000000)
    (x := 89378902/100000000) (y := 89194764/100000000) h3 h' (by norm_num)
  · constructor <;> norm_num [SlopeOK,fixed,marginal]
  all_goals norm_num [CondensedFrontier.Price.Tilt,shape,CondensedFrontier.Price.slope]

end CondensedApex.Scale
