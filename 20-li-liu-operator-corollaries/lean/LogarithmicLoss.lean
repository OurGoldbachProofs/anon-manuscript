import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogarithmicLoss

theorem exclusion (p v s ε : ℝ) (hv : v ≤ 1/8) (hs : s ≤ 1/4)
    (he : min (p/2) (p-2*v) ≤ s+ε) (hε : 0 ≤ ε) :
    p ≤ 1/2+2*ε := by
  rcases min_le_iff.mp he with h | h <;> linarith

theorem pairWindow (x y z t D : ℝ)
    (hy : y ≤ 1/2+D) (hz : z ≤ 1/2+D) (ht : t ≤ 1/2+D)
    (hs : x+y+z+t = 2) : 1/2-3*D ≤ x := by linarith

theorem splitPair (x y z D : ℝ) (hx : x+y ≤ 1/2+D)
    (hy : x+z ≤ 1/2+D) (hz : 1/2-D ≤ y+z) :
    x ≤ 1/4+3*D/2 := by linarith

theorem pairSum (d a b c f w h : ℝ)
    (ha : 4/5-w+h ≤ 2/5+d+a) (hb : 4/5-w+h ≤ 2/5+d+b)
    (hc : 4/5-w+h ≤ 2/5+d+c) (hf : 4/5-w+h ≤ 2/5+d+f)
    (hs : 2/5+d+a+b+c+f ≤ 2) (hd : d ≤ 0) :
    h ≤ w ∧ (-4*w+4*h)/3 ≤ d := by constructor <;> linarith

theorem rankCosts (A : ℝ) :
    2*A+1+4-3 = 2*A+2 ∧ 3-2*A = 1-2*(A-1) := by
  constructor <;> ring

theorem fourImpossible (p v s l η : ℝ)
    (hv : v ≤ 1/8) (hp : 1/2 ≤ p) (hl : 0 < l) (hη : η ≤ l/4)
    (hs : s ≤ 1/4-6*l+η)
    (hr : min (p/2) (p-2*v) ≤ s+4*l+η) : False := by
  rcases min_le_iff.mp hr with h | h <;> linarith

theorem renormalize (u v a r σ i b t l ε : ℝ)
    (hb : b = 2-a) (hi : i = 1+2*v-u+a-σ)
    (hf : 3/2-v-a+σ-2*l-ε ≤ t)
    (h : i+2*t ≤ 1+r+b-4*l) (hr : r ≤ 1) :
    σ ≤ u+2*ε := by linarith

theorem occupied (v a b n σ t l ε : ℝ)
    (hb : b = 2-a) (hf : 3/2-v-a+σ-2*l-ε ≤ t)
    (h : n+2*t ≤ 2*b-4*l) : n ≤ 1+2*v-2*σ+2*ε := by linarith

theorem chain (i : ℕ) :
    let degree := 2*(4*i+1)
    let paths := 2*degree+1
    degree+2*paths+3 = 40*i+15 := by dsimp; omega

theorem oldLog (u w d σ e p x l : ℝ) (hl : 0 < l)
    (hw : -11*l ≤ w) (hd : -(4*w+44*l)/3 ≤ d)
    (hs : σ ≤ u+6*l) (he : 0 ≤ e) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hu : u+w ≤ 1/20-36*l) :
    -4/5+6*u+10*σ-8*e-11*p-3*x+5*w/2-2*d+335*l < -32*l := by linarith

theorem finalLog (u w d σ e p x l η : ℝ) (hl : 0 < l)
    (hw : l-η ≤ w) (hd : (-4*w+4*(l-η))/3 ≤ d)
    (hs : σ ≤ u+2*η) (he : -2*η ≤ e) (hp : -η ≤ p) (hx : 0 ≤ x)
    (hu : u+w ≤ 1/20-6*l+η) (hη : η ≤ l/16) :
    -4/5+6*u+10*σ-8*e-11*p-3*x+5*w/2-2*d+95*l+η < -9*l := by linarith

theorem unorderedPair (u v : ℝ) :
    (u+v)^2 + u^2+v^2 = 2*(u^2+u*v+v^2) := by ring

theorem fourthProjection (a b t : ℝ) (ha : 0 ≤ a)
    (h : a-6*t+b = 0) (ht : t^2 ≤ a*b) : b ≤ 34*a := by
  by_contra! g
  have h₁ := mul_pos (sub_pos.mpr g) (show 0 < b by linarith)
  nlinarith only [h₁, ht, sq_nonneg a, congrArg (fun x : ℝ => x^2)
    (show a+b = 6*t by linarith)]

end LogarithmicLoss

#print axioms LogarithmicLoss.exclusion
#print axioms LogarithmicLoss.pairWindow
#print axioms LogarithmicLoss.splitPair
#print axioms LogarithmicLoss.pairSum
#print axioms LogarithmicLoss.rankCosts
#print axioms LogarithmicLoss.fourImpossible
#print axioms LogarithmicLoss.renormalize
#print axioms LogarithmicLoss.occupied
#print axioms LogarithmicLoss.chain
#print axioms LogarithmicLoss.oldLog
#print axioms LogarithmicLoss.finalLog
#print axioms LogarithmicLoss.unorderedPair
#print axioms LogarithmicLoss.fourthProjection
