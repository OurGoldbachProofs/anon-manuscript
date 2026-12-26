module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace CoupledArcBounds

/-- Propagate both errors along the same walk. -/
theorem joined_errors (Z X Y F G H q a b c i j : ℝ) :
    b*Z-a*c*Y = b*(Z-a*X)+a*(b*X-c*Y) ∧
    a*c*F-b*q*H-(c*i+q*j) = c*(a*F-q*G-i)+q*(c*G-b*H-j) := by
  constructor <;> ring

/-- Coordinates of the dual normal after a triangular shear. -/
theorem local_cofactors (n m k N M K F G t : ℝ) :
    let d := n*M-N*m
    let i := k*M-K*m
    let j := k*N-K*n
    let e := n*F-m*G-k
    let E := N*F-M*G-K
    (d*G-j = N*e-n*E) ∧
    (d*F-i-t*(d*G-j) = (M-N*t)*e-(m-n*t)*E) := by
  dsimp
  constructor <;> ring

theorem primitive_plane {n m k i j d : ℤ} (h : n*i-m*j=k*d)
    (hd : d=0) : n*i=m*j := by rw [hd, mul_zero] at h; exact sub_eq_zero.mp h

theorem fixed_frequency (d F G i j Z x : ℝ) :
    Z*(d*F-i) - x*(d*G-j) = Z*(d*F-i-x/Z*(d*G-j)) ∨ Z=0 := by
  by_cases h : Z=0
  · exact Or.inr h
  · left
    rw [mul_sub Z (d*F-i), ← mul_assoc Z (x/Z), mul_div_cancel₀ _ h]

/-- The two-dimensional determinant divided by the number of incidences. -/
theorem normal_scales {a h L D E t count : ℝ}
    (hc : count = a+2*h-L+t) :
    a+2*h-L-count = -t ∧
    a+h+(h+E-D)-count = L-D+E-t ∧
    h-L+(h+E-D)-count = E-t-a-D := by
  constructor
  · linarith
  constructor <;> linarith

theorem line_shortfall {a h L t R n : ℝ}
    (enough : a+2*h-L > 2*R-2)
    (mass : a+2*h-R ≤ n)
    (few : n ≤ a+2*h-(a+2*h-L+t))
    (layer : 2-R ≤ t) : False := by linarith

theorem volume_shortfall {a h L D E t R count : ℝ}
    (gap : D-h > E+R-2)
    (weight : count = a+2*h-L+t)
    (layer : 2-R ≤ t)
    (volume : count ≤ a+2*h-L+h+E-D) : False := by linarith

theorem denominator_cost {t R b c w : ℝ}
    (layer : 2-R ≤ t) (points : b ≤ R+t)
    (fixing : c ≤ b-t+w) : c ≤ R+w ∧ -t ≤ R-2 := by constructor <;> linarith

theorem one_twist_contradiction {D E L a t R b c w : ℝ}
    (layer : 2-R ≤ t) (points : b ≤ R+t) (fixing : c ≤ b-t+w)
    (choices : w ≤ max 0 (L-D-a+E-t))
    (gap : D > E+2*R+max 0 (L-D-a+E+R-2))
    (test : D ≤ c+2+E-t) : False := by
  have h : w ≤ max 0 (L-D-a+E+R-2) :=
    choices.trans (max_le_max le_rfl (by linarith))
  linarith

#print axioms joined_errors
#print axioms local_cofactors
#print axioms primitive_plane
#print axioms fixed_frequency
#print axioms normal_scales
#print axioms line_shortfall
#print axioms volume_shortfall
#print axioms denominator_cost
#print axioms one_twist_contradiction

end CoupledArcBounds
