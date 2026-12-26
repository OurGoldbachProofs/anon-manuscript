import CondensedFrontier.PriceChord

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

def delta : ℝ := 105/1000000
def C : ℝ := root (27/16*(1-delta))

lemma C_pos : 0 < C := root_pos (by norm_num [delta])
lemma C_cube : C^3 = 27/16*(1-delta) := root_cube (by norm_num [delta])
lemma C_value : C^3 = 5399433/3200000 := by rw [C_cube]; norm_num [delta]

def shape (w x : ℝ) := 2*w*x^3 + (1+x+x^2)*(1-3*x/2+x^3/2)
def slope (w x : ℝ) := 6*w*x^2+(1+2*x)*(1-3*x/2+x^3/2)+(1+x+x^2)*(3/2)*(x^2-1)

lemma shape_support {w s x : ℝ} (hw : 0 ≤ w) (hs : 65/100 ≤ s) (hx : 65/100 ≤ x) :
    shape w s + slope w s * (x-s) ≤ shape w x := by
  let a := s-65/100
  let b := x-65/100
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  have hb : 0 ≤ b := sub_nonneg.mpr hx
  let z := (x^3+2*x^2*s+3*x*s^2+4*s^3)/2 + (x^2+2*x*s+3*s^2)/2 +
    (2*w-1)*(x+2*s)-1/2
  have hz : 0 ≤ z := by
    unfold z
    rw [show x = b+65/100 by unfold b; ring,show s = a+65/100 by unfold a; ring]
    ring_nf
    positivity
  unfold shape slope
  have ht := mul_nonneg hz (sq_nonneg (x-s))
  unfold z at ht
  linarith only [ht]

def Tilt (w s m : ℝ) : Prop :=
  65/100 ≤ s ∧
  m*w+245/100000 ≤ shape w s+slope w s*(65/100-s) ∧
  m*w+245/100000 ≤ shape w s+slope w s*(97/100-s)

lemma affine_pair {a b x y z : ℝ} (hl : a ≤ x) (hr : x ≤ b)
    (ha : 0 ≤ y*a+z) (hb : 0 ≤ y*b+z) : 0 ≤ y*x+z := by
  rcases le_total 0 y with h|h
  · linarith only [ha,mul_le_mul_of_nonneg_left hl h]
  linarith only [hb,mul_le_mul_of_nonpos_left hr h]

lemma endpoint {w s x m : ℝ} (ht : Tilt w s m) (hw : 0 ≤ w)
    (hx : 65/100 ≤ x) (hx' : x ≤ 97/100) : m*w+245/100000 ≤ shape w x := by
  have he := affine_pair (y := slope w s) (z := shape w s-slope w s*s-m*w-245/100000)
    hx hx' (by linarith only [ht.2.1]) (by linarith only [ht.2.2])
  linarith only [he,shape_support hw ht.1 hx]

def saving (g R : ℝ) := g*(1+g*R/3)/3
def diff (R : ℝ) := saving (5/16) R - saving (15/64) R
def charge (R : ℝ) := diff R*(1-2*delta)/(3*(35/64)*(3/4)^4)
def fixedFee (R H : ℝ) :=
  saving (5/16) R*(1-H)-charge R*(1-35/64)-diff R*(1-2/3*(3/4)^2+4*(48/100000)/(3/4)^2)

structure Band (a b m H t R : ℝ) : Prop where
  left : 0 < a
  bound : a ≤ b
  density : 0 < m
  ceiling : m ≤ 18/10
  short : b*m ≤ 3/10
  portion : R = a*m^2
  rpos : 0 < R
  rle : R ≤ 1
  scale : 0 < t
  small : t ≤ 3/4
  gpos : 0 < 9*H-6*t^2
  discount : 0 < fixedFee R H
  split : 4 ≤ 27*(fixedFee R H)^2*charge R*(1-delta)^2*(27/16)*(7*m^2)^2
  deficit : (422/1000000*(1+3*saving (5/16) R*R))^5 <
    (saving (5/16) R*R*(9*H-6*t^2))^5*t^7

def Offer (w : ℝ) : Prop :=
  ∃ m H t R a b, a ≤ w ∧ w ≤ b ∧ Band a b m H t R ∧
    ∀ x : ℝ, 65/100 ≤ x → x ≤ 97/100 → m*w+245/100000 ≤ shape w x

lemma offer {a b w m H t s p : ℝ} (hw : a ≤ w) (hw' : w ≤ b)
    (hb : Band a b m H t (a*m^2)) (ha : Tilt a s m) (hc : Tilt b p m) : Offer w := by
  refine ⟨m,H,t,a*m^2,a,b,hw,hw',hb,?_⟩
  intro x hx hx'
  have h₁ := endpoint ha hb.left.le hx hx'
  have h₂ := endpoint hc (hb.left.le.trans hb.bound) hx hx'
  unfold shape at h₁ h₂ ⊢
  have hh := affine_pair (y := 2*x^3-m)
    (z := (1+x+x^2)*(1-3*x/2+x^3/2)-245/100000)
    hw hw' (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [hh]

theorem table {w : ℝ} (hw : 7/100 ≤ w) (hw' : w ≤ 1522/10000) : Offer w := by
  rcases le_total w (1100/10000) with hr|hl0
  · apply offer (m := 17680/10000) (H := 600/10000) (t := 195/1000)
      (s := 9533691/10000000) (p := 9268095/10000000) hw hr
    · constructor <;> norm_num [fixedFee,charge,diff,saving,delta]
    all_goals norm_num [Tilt,shape,slope]
  rcases le_total w (1340/10000) with hr|hl1
  · apply offer (m := 17290/10000) (H := 440/10000) (t := 165/1000)
      (s := 9268095/10000000) (p := 9109295/10000000) hl0 hr
    · constructor <;> norm_num [fixedFee,charge,diff,saving,delta]
    all_goals norm_num [Tilt,shape,slope]
  rcases le_total w (1450/10000) with hr|hl2
  · apply offer (m := 17110/10000) (H := 370/10000) (t := 155/1000)
      (s := 9109295/10000000) (p := 9036689/10000000) hl1 hr
    · constructor <;> norm_num [fixedFee,charge,diff,saving,delta]
    all_goals norm_num [Tilt,shape,slope]
  rcases le_total w (1500/10000) with hr|hl3
  · apply offer (m := 17030/10000) (H := 345/10000) (t := 150/1000)
      (s := 9036689/10000000) (p := 9003728/10000000) hl2 hr
    · constructor <;> norm_num [fixedFee,charge,diff,saving,delta]
    all_goals norm_num [Tilt,shape,slope]
  apply offer (m := 16999/10000) (H := 335/10000) (t := 145/1000)
    (s := 9003728/10000000) (p := 8989234/10000000) hl3 hw'
  · constructor <;> norm_num [fixedFee,charge,diff,saving,delta]
  all_goals norm_num [Tilt,shape,slope]

end CondensedFrontier.Price
