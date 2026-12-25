module
public import Cluster

@[expose] public section
namespace ShortArcSpectral

/-- In Q units, n is the logarithm of X times the layer measure.
e is in X units. Near maximal weighted mass forces two equalities. -/
theorem forced_slice {n x u e : ℝ}
    (vol : n ≤ 2-23/20+4*e)
    (moment : n+2*(3-x)-2 ≤ 19/4)
    (weighted : 9/5 ≤ n+3-x-2-2*e)
    (size : n = 1+x-u) :
    x = 1/20+2*e ∧ u = 1/5-2*e ∧ x+u = 1/4 ∧ n = 17/20+4*e := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- A subgroup in the open gap saves on both the diagonal and the
two balanced Schur costs. -/
theorem row_gap {p u e : ℝ} (hu : u = 1/5-2*e) (lo : 2/5 < p)
    (hi : p < 3/4+u) :
    2*e+p/2-23/40 < -(u/2) ∧ e-p/4 < -(u/2) := by
  constructor <;> linarith

theorem two_atoms {u : ℝ} (h : 3/4+u ≤ 2/5+2/5) : u ≤ 1/20 := by
  linarith

/-- The original-scale graph, with the Schur exclusion in place of
the old grouping inequality. -/
theorem original_paths {u v e π ξ l H z : ℝ}
    (hu : 0 ≤ u) (hc : u ≤ 1/20) (hv : v ≤ u)
    (he : 0 ≤ e) (hp : 0 ≤ π) (hx : 0 ≤ ξ)
    (hl : l ≤ max 0 (1/20-u-2*v))
    (hh : H = 2*(u-e)+2*v-3*π-ξ+l)
    (hz : z = 5/4-3*u+e+2*π+ξ+2*H) :
    H ≤ 1/5 ∧ z ≤ 3/2 ∧
    H-(3/4+u)/2+2*z-14/5 ≤ (27/2)*(u-1/20) ∨
    H ≤ 1/5 ∧ z ≤ 3/2 ∧ H-(3/4+u)/2+2*z-14/5 ≤ -(17/40) := by
  rcases le_max_iff.mp hl with h|h
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
  · right; refine ⟨?_,?_,?_⟩ <;> linarith

theorem original_wall {u e x H z W : ℝ} (hs : x+u = 1/4)
    (he : u = 1/5-2*e) (lo : 0 ≤ u) (hi : u ≤ 1/20)
    (hh : H ≤ 1/5) (hz : z ≤ 3/2) (hw : 6/5 ≤ W) (hw' : W ≤ z)
    (hp : H-(3/4+u)/2+2*z-14/5 ≤ (27/2)*(u-1/20) ∨
     H-(3/4+u)/2+2*z-14/5 ≤ -(17/40))
    (sat : 0 ≤ H-(3/4+u)/2+(z-W)/2+max 0 (2*W-14/5)) :
    u = 1/20 ∧ x = 1/5 ∧ e = 3/40 ∧ H = 1/5 ∧ W = 3/2 ∧ z = 3/2 := by
  rcases le_total 0 (2*W-14/5) with h|h
  · rw [max_eq_right h] at sat
    rcases hp with h'|h'
    · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · exfalso; linarith
  · rw [max_eq_left h] at sat; exfalso; linarith

#print axioms forced_slice
#print axioms row_gap
#print axioms two_atoms
#print axioms original_paths
#print axioms original_wall
end ShortArcSpectral
