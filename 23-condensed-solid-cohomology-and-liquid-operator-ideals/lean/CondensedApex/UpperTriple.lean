import CondensedApex.UpperWidth

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

def slope3 (r : ℝ) := 1/(3*r^2)
def line (r z : ℝ) := 1-slope3 r*(1-z)-2*r/3
def base (r z : ℝ) := line r (z/2)
def bonus (r s t R : ℝ) := (line s R+3*line t (R/3))/4-base r R
def tariff (t R : ℝ) := 3/4*line t (R/3)/R
def charge (t R : ℝ) := 9994/10000 * tariff t R / (3*(3/4)^5)
def saving3 (r s t R F U Z : ℝ) := base r Z + 69/100*bonus r s t R -
    tariff t R*(1-2/3*(3/4)^2+4*(95/100000)/(3/4)^2)*Z - charge t R*Z/4-F*U
def test (r s t R F a b U Z : ℝ) := 12*b*(2/3*saving3 r s t R F U Z-2/7*base r Z*a^2)
def lower (m n c U e : ℝ) := 2*c*(3*U*m+n-tax e)-c^2*(3*U)

structure Triple (r s t R F : ℝ) : Prop where
  pos : 0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < R ∧ 0 < F
  price : 0 < tariff t R ∧ 0 < bonus r s t R
  domain : 0 < base r R ∧ base r (45/100) ≤ 1/10
  order : slope3 s ≤ 1 ∧ slope3 t ≤ slope3 s
  fee : (slope3 s-slope3 t)/4 ≤ 3*charge t R*(49/100)^4
  low : 2*slope3 r ≤ slope3 s+slope3 t
  high : 2*slope3 r ≤ slope3 s+4*tariff t R
  young : 4 ≤ 27*F^2*(27/16)*(1-297/1000000)^2*charge t R

def vertex (r s t R F a b m n c U e d : ℝ) : Prop :=
  R ≤ lower m n c U e ∧
    221/100*(594/1000000-e)-33/100*(d-e) <
      test r s t R F a b U (lower m n c U e)

def face (r s t R F a b m n c U x d : ℝ) : Prop :=
  contact (3*U) x (m*(3*U)+n) ∧ 3*U*m+n-tax 0 ≤ 1879/1000*(3*U) ∧
  vertex r s t R F a b m n c U 0 d ∧
  vertex r s t R F a b m n c U d d ∧
  vertex r s t R F a b m n c U (594/1000000-d) (594/1000000-d)

structure Sheet (r s t R F a b m n c A B x y : ℝ) : Prop where
  valid : Triple r s t R F
  data : 0 < A ∧ 0 < c ∧ 0 < a ∧ a ≤ 49/100 ∧ 0 < b ∧ b^5 ≤ a^6
  triangle : 802/100*B ≤ R
  mono : 0 < test r s t R F a b 0 1-test r s t R F a b 0 0
  left : face r s t R F a b m n c A x (222/1000*A^2)
  right : face r s t R F a b m n c B y (222/1000*A^2)

def Chart (U : ℝ) := ∃ r s t R F a b m n c A B x y, A ≤ U ∧ U ≤ B ∧
  Sheet r s t R F a b m n c A B x y

end CondensedApex.Roll
