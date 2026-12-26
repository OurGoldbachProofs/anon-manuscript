import CondensedZenith.LowerRay
import CondensedZenith.LowerEdge
import CondensedZenith.LowerInteger
import CondensedZenith.LowerSimplex

/-! Homogeneous integer evaluation and normalization after intersecting an edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def formValue (a : Form) (r : Ray) : ℤ :=
  (∑ i, a.coeff i * (r.top i : ℤ)) - rightSide a * r.bot

def totalValue (r : Ray) : ℤ :=
  87691^4 * (∑ i, (r.top i:ℤ)) - (∑ i, weightNumerator i)^2 * r.bot

lemma projectedScale (p : Plane) {r : Ray} (h : 0 < r.top 0) :
    slack (projectPlane p) r.norm * r.top 0 =
      (∑ i, p.coeff i * (r.top i:ℝ)) - p.rhs * r.bot := by
  simp only [slack,pairing,sub_mul,Finset.sum_mul,mul_assoc,clearScale h]
  simp [projectPlane,Fin.sum_univ_four,Ray.tail]
  ring

theorem integerScale (a : Form) {r : Ray} (h : 0 < r.top 0) :
    (formValue a r : ℝ) = slack (projectPlane (cut (translated a))) r.norm * r.top 0 := by
  rw [projectedScale _ h,rhsEq]
  unfold formValue
  push_cast
  rfl

theorem totalScale {r : Ray} (h : 0 < r.top 0) :
    (totalValue r : ℝ) = slack totalPlane r.norm * r.top 0 * 87691^4 := by
  rw [totalPlane,projectedScale _ h,totalValue]
  push_cast
  norm_num [weightNumerator,Fin.sum_univ_four,mass,Z,H,wt,rad]
  ring

def reducedMeet (x y z : Ray) (a b g : ℤ) :=
  (∀ i, g * z.top i = a * y.top i - b * x.top i) ∧
    g * z.bot = a * y.bot - b * x.bot

lemma reducedTail {x y z : Ray} {a b g : ℤ} (h : reducedMeet x y z a b g) (i : I) :
    g * z.tail i = a * y.tail i - b * x.tail i := by
  fin_cases i
  · exact h.1 1
  · exact h.1 2
  · exact h.1 3
  exact h.2

lemma meetCoordinate {x y z : Ray} {a b g : ℤ}
    (h : reducedMeet x y z a b g) (hx : 0 < x.top 0) (hy : 0 < y.top 0)
    (hz : 0 < z.top 0) (i : I) :
    z.norm i * ((a : ℝ) * y.top 0 - (b : ℝ) * x.top 0) =
      (a : ℝ) * y.norm i * y.top 0 - (b : ℝ) * x.norm i * x.top 0 := by
  have he := congrArg (fun v : ℤ => (v : ℝ)) (h.1 0)
  have hf := congrArg (fun v : ℤ => (v : ℝ)) (reducedTail h i)
  push_cast at he hf
  rw [← he,mul_assoc,mul_assoc (b:ℝ),clearScale hx,clearScale hy,
    mul_left_comm,clearScale hz,hf]

/-- The normalization factor can be any positive common divisor. -/
theorem integerCross {x y z : Ray} {a b g : ℤ} {s : ℝ} {p : Plane}
    (h : reducedMeet x y z a b g) (hx : 0 < x.top 0) (hy : 0 < y.top 0)
    (ha : 0 < a) (hb : b < 0) (hg : 0 < g) (hs : 0 < s)
    (he : (a : ℝ) = slack p x.norm * x.top 0 * s)
    (hf : (b : ℝ) = slack p y.norm * y.top 0 * s) :
    0 < z.top 0 ∧ z.norm = crossingPoint p x.norm y.norm := by
  have zz : 0 < g * (z.top 0 : ℤ) := by
    rw [h.1]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hb (by exact_mod_cast hx)).trans
      (mul_pos ha (by exact_mod_cast hy)))
  have hz : 0 < z.top 0 := by exact_mod_cast pos_of_mul_pos_right zz hg.le
  refine ⟨hz,?_⟩
  have hu : (0:ℝ) < x.top 0 := by exact_mod_cast hx
  have hv : (0:ℝ) < y.top 0 := by exact_mod_cast hy
  have hp : 0 < slack p x.norm := by
    have hh : 0 < slack p x.norm * x.top 0 * s := by rw [← he]; exact_mod_cast ha
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hh hs.le) hu.le
  have hn : slack p y.norm < 0 := by
    have hh : slack p y.norm * y.top 0 * s < 0 := by rw [← hf]; exact_mod_cast hb
    exact neg_of_mul_neg_left (neg_of_mul_neg_left hh hs.le) hv.le
  funext i
  apply (eq_div_iff (sub_pos.mpr (hn.trans hp)).ne').mpr
  apply mul_right_cancel₀ (mul_pos (mul_pos hu hv) hs).ne'
  have hw := meetCoordinate h hx hy hz i
  rw [he,hf] at hw
  linarith only [hw]

end CondensedZenith.Anisotropic
