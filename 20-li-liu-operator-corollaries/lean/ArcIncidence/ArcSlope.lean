module
public import MixedRows

@[expose] public section
namespace ArcIncidence

/-- a and b are the two smallest exponents, in increasing order. -/
structure ArcData (t s u a b : ℝ) : Prop where
  smoothing : 0 ≤ t
  base : 0 ≤ s
  line : 8*s+t < 2/5
  plateau : t/2+s < 2/15
  mass : 0 ≤ u
  order : a ≤ b
  total : a+4*b ≤ 2
  cap : b ≤ 2/5+2*s
  bottom : 2 ≤ a+b+3*(2/5+2*s)
  pair : 4/5-t/2-s+u ≤ a+b

theorem slot_cut {t s u L g : ℝ} (line : 8*s+t < 2/5) (sm : 0 ≤ t)
    (flat : t/2+s < 2/15) (mass : 0 ≤ u)
    (left : L=2/5+2*s) (right : g=4/5-t/2-s+u) :
    L < 1/2 ∧ 3*L/2 < g ∧ 2/3 < g ∧ 4*L < 2 ∧ 2 < 3*g := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem primal_sizes {a b c d e J L : ℝ}
    (order : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e)
    (mass : a+b+c+d+e+J=2) (hn : 0 ≤ J) (cap : e+J ≤ L) :
    a+4*b ≤ 2 ∧ a+b ≤ 4/5 ∧ 2 ≤ a+b+3*L ∧ 2 ≤ a+4*L ∧
    2 ≤ 5*L-4*J := by
  obtain ⟨_,_,_,_⟩ := order
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem arc_range {t s u a b F W ρ : ℝ} (data : ArcData t s u a b)
    (level : F=1/5+t/2+s) (lift : 2*W=2-t+b) (loss : ρ=s-(b-2/5)/2) :
    2*(F-u)/3 < a ∧ F-u < b ∧ 0 ≤ ρ ∧ 2*b+ρ < W ∧ ρ < b ∧
    2*b+u < 1 ∧ b+t+u < 1 ∧ u+ρ < a ∧ W+t < 17/10 ∧
    W < 2-t-b ∧ W-(1-F+u)=b-u+ρ ∧ u ≤ t/2+s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := data
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Cost conditions for both rank reduction and rotation. -/
structure GraphTests (t u s a b H z : ℝ) : Prop where
  degree : H+s-(b-2/5)/2 < b
  plane : z < 2-t+a-2*b
  multiple : z < 4*b
  partner : z < (2-t+a)/2+b
  grid : z+t < 17/10
  area : 2*H+2*z-(2-t+a) < 4/5-t/2-s+u+b
  single : 2*H+z < 2*(4/5-t/2-s+u)+b
  low : 2*H < 4/5-t/2-s+u
  floor : 2*H+2*(z-(2-t+a)/2)/3 < 4/5-t/2-s+u
  rotate : 2*H+4*z-2*(2-t+a)-2*b < 4/5-t/2-s+u

set_option maxHeartbeats 2200000 in
theorem arc_lp {t u s a b H z : ℝ} (data : ArcData t s u a b)
    (env : (H ≤ 2*u+2*s-(b-2/5) ∧ z ≤ 6/5-t/2+5*s+u-2*(b-2/5)) ∨
      (H ≤ u+6/5-t/2+s+a+b-(2-t) ∧ z ≤ 3*(6/5-t/2+s)-u+2*a+2*b-2*(2-t))) :
    GraphTests t u s a b H z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := data
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith

theorem arc_contradiction {t u s a b H z R w D n : ℝ}
    (test : GraphTests t u s a b H z)
    (cut : R=max ((2-t+a)/2) ((z+(2-t+a))/3))
    (row : R ≤ w) (top : w ≤ z) (deg : 2*b-H ≤ D)
    (pop : n ≤ w-(4/5-t/2-s+u))
    (routeCount : 2*D ≤ 2*max 0 (2*w-(2-t+a)-b)+n+2*(4*b-w)-(4*b-z)) :
    False := by
  have eq : R=max ((2-t+a)/2) ((z+2*((2-t+a)/2))/3) := by
    rw [cut]; ring_nf
  have floor := optimize_floor eq test.partner test.low test.floor
  have neg := rotation (W := (2-t+a)/2) (b := b) row top floor.2.2.2 (by linarith [test.rotate])
  have cnt := path_budget (W := (2-t+a)/2) deg pop (z := z) (by
    rw [show 2*((2-t+a)/2)=2-t+a by ring]; exact routeCount)
  linarith

#print axioms slot_cut
#print axioms primal_sizes
#print axioms arc_range
#print axioms arc_lp
#print axioms arc_contradiction
end ArcIncidence
