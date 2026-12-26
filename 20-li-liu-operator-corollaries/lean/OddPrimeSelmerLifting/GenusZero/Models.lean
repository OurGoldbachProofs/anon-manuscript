import OddPrimeSelmerLifting.Curves
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Tate
variable {K : Type} [CommRing K]

def b₂ (b c : K) := (1-c)^2 - 4*b
def b₄ (b c : K) := -(1-c)*b
def c₄ (b c : K) := b₂ b c ^ 2 - 24*b₄ b c
def delta (b c : K) :=
  b₂ b c ^ 2 * b^3 - 8*b₄ b c ^ 3 - 27*b^4 + 9*b₂ b c*b₄ b c*b^2

def onCurve (b c x y : K) := y^2 + (1-c)*x*y - b*y = x^3 - b*x^2

theorem multiples (b c : K) :
    onCurve b c b (b*c) ∧ onCurve b c c (b-c) ∧
    ∀ x : K, (c*x)^2+(1-c)*x*(c*x)-b*(c*x)-(x^3-b*x^2) = -x*(x-b)*(x-c) := by
  unfold onCurve
  refine ⟨by ring, by ring, fun x => by ring⟩

theorem five (t : K) :
    delta t t = t^5*(t^2-11*t-1) ∧
    c₄ t t = (t^2-11*t-1)^2+10*t*(t^2-11*t-1)+5*t^2 ∧
    t*t + (1-t)*t - t = 0 := by
  unfold delta c₄ b₂ b₄
  exact ⟨by ring, by ring, by ring⟩

def D (t : K) := t*(t-1)
def N (t : K) := t^3-8*t^2+5*t+1

theorem seven (t : K) :
    delta (t*D t) (D t) = D t ^ 7 * N t ∧
    c₄ (t*D t) (D t) = (t^2-t+1)*(N t ^ 2+5*N t*D t+D t ^ 2) ∧
    N t ^ 2+13*N t*D t+49*D t ^ 2 = (t^2-t+1)^3 ∧
    (t*D t)*(t*D t-D t) = D t ^ 3 := by
  unfold delta c₄ b₂ b₄ D N
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem fourth_chord (t x : K) :
    let c := D t
    let b := t*c
    let y := (t-1)*x
    y^2+(1-c)*x*y-b*y-(x^3-b*x^2) = -x*(x-c)^2 := by
  dsimp [D]
  ring

theorem three (d a b : K) :
    (4*d*a^2)^2 - 24*(4*d*a*b) = 16*d*a*(d*a^3-6*b) ∧
    (16*d*a*(d*a^3-6*b))^3 =
      16*d^2 * (4*d*a^3) * (4*d*a^3-24*b)^3 := by
  constructor <;> ring

end Tate

end OddPrimeSelmerLifting.GenusZero
