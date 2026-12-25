module
public import Arcs

@[expose] public section
namespace ShortArcSpectral

/-- Equalities at the central scale leave a gap in the subset sums. -/
theorem cluster_gap {u x d p : ℝ} (hu : 0 ≤ u)
    (h : Budget u x (8/35) d p) (hf : u+x+8/35-d ≤ 11/35)
    (hp : 2/5 < p) : 24/35 ≤ p := by
  rcases alternatives hu h with h|h|h <;> linarith

theorem cluster_sizes {u x d r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/20)
    (hd : d ≤ 8/35) (hf : u+x+8/35-d = 11/35) (hr : 1-u ≤ r) :
    1+x-d = 38/35-u ∧ 1-x+d-8/35 = 24/35+u ∧
    1/2+x/2 < 24/35 ∧ 1/30 ≤ 2/5-x-2*u ∧
    4/5 < r ∧ 8/5 < 2*r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The occupied images at the coarse scale each consume the selected
multiplicity at the fine scale. -/
theorem coarse_incidence {u σ τ : ℝ} (hs : σ ≤ u) (ht : 0 ≤ τ)
    (hc : 38/35-2*u+2/5-σ+τ ≤ 38/35-2*u+2/5) :
    0 ≤ σ-τ ∧ σ-τ ≤ u ∧
    38/35-u-2*σ+τ ≤ 38/35-u-2*(σ-τ) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem rectangles {n a π ξ r l : ℝ} :
    2*(n+3*a-2*r+π)-(n+2*a-π-ξ+l) =
    n+4*a-4*r+3*π+ξ-l := by ring

/-- Summing over the fixed pair of prime labels before selecting the graph. -/
theorem lifted_degree {n a π ξ v r l : ℝ} :
    n+4*a-4*r+3*π+ξ-l-(n+2*v-2*r+2*a) =
    2*a-(2*r+2*v-3*π-ξ+l) := by ring

theorem path_budget {u v e π ξ l H z : ℝ}
    (hu : 0 ≤ u) (hc : u ≤ 1/20) (hv : v ≤ u)
    (he : 0 ≤ e) (hp : 0 ≤ π) (hx : 0 ≤ ξ)
    (hl : l ≤ max 0 (4/35-u-2*v))
    (hh : H = 2*(u-e)+2*v-3*π-ξ+l)
    (hz : z = 38/35-3*u+e+2*π+ξ+2*H) :
    H ≤ 1/5 ∧ z ≤ 187/140 ∧ H+v < 2/5 ∧ z < 8/5-8/35 := by
  rcases le_max_iff.mp hl with h|h <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem graph_pruning {u v e π ξ l : ℝ}
    (hu : u ≤ 1/20) (hv : v ≤ u) (hv0 : 0 ≤ v) (he : 0 ≤ e)
    (hp : 0 ≤ π) (hx : 0 ≤ ξ)
    (hl : l ≤ max 0 (4/35-u-2*v)) :
    v < 2/5-(u-e)+π ∧ v < 2/5-2*(u-e)+2*π+ξ-l := by
  rcases le_max_iff.mp hl with h|h <;> constructor <;> linarith

theorem row_deletions {g H z r : ℝ} (hg : 24/35 ≤ g)
    (hh : H ≤ 1/5) (hz : z ≤ 187/140) (hr : 19/20 ≤ r) :
    max (2*z-76/35) (z-r+8/35) ≤ 43/70 ∧
    2*H+43/70-g-2/5 ≤ -(1/14) ∧ 2*H-g ≤ -(2/7) ∧
    z-38/35-2/5 < 0 ∧ z+8/35 < 17/10 := by
  refine ⟨max_le ?_ ?_,?_,?_,?_,?_⟩ <;> linarith

/-- Both summands in the rotated path inequality save a fixed power. -/
theorem rotated_saving {g H z W : ℝ} (hg : 24/35 ≤ g) (hh : H ≤ 1/5)
    (hz : z ≤ 187/140) (hw : 38/35 ≤ W) (hw' : W ≤ z) :
    H-g/2+(z-W)/2+max 0 (2*W-76/35-2/5) ≤ -(1/56) := by
  rcases le_total 0 (2*W-76/35-2/5) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

#print axioms cluster_gap
#print axioms cluster_sizes
#print axioms coarse_incidence
#print axioms rectangles
#print axioms lifted_degree
#print axioms path_budget
#print axioms graph_pruning
#print axioms row_deletions
#print axioms rotated_saving

end ShortArcSpectral
