module
public import PrimeDilation.Grid
@[expose] public section
namespace PrimeDilation

/-- t is the smoothing exponent. Y is the logarithmic coarse bandwidth,
W the square-root scale for lifting a single edge. -/
structure Arc (t u g Y W : ℝ) : Prop where
  pos : 0 ≤ t
  cap : t < 4/15
  mass : 0 ≤ u
  pair : u ≤ t/2
  grid : g = 4/5-t/2+u
  band : Y = 2-t
  lift : W = 6/5-t/2

theorem one_edge {t u g Y W : ℝ} (h : Arc t u g Y W) :
    W-g = 2/5-u ∧ 2*W-Y = 2/5 ∧ W+2/5 < Y ∧ 4/5 < W ∧
    (0 < u → W-2/5 < g) := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  refine ⟨by linarith,by linarith,by linarith,by linarith,fun _ => ?_⟩
  linarith

/-- The support and fine incidence losses are included before taking pairs. -/
theorem first_pairs {n u I cells pairs v b σ τ : ℝ}
    (support : I = n-b+2/5-v) (amp : b+v+τ ≤ σ)
    (cover : cells ≤ n+u-2*σ+τ) (cs : 2*I ≤ cells+pairs) :
    n+4/5-u+τ ≤ pairs := by linarith

/-- A primitive row of denominator exponent l and height exponent w.
The last term counts distinct label ratios with fixed endpoints. -/
theorem row_saturation {t u g Y W l w n b τ : ℝ}
    (h : Arc t u g Y W) (bl : 0 ≤ b) (tl : 0 ≤ τ)
    (den : l ≤ w) (hi : w ≤ W) (pop : n ≤ w-g)
    (edges : 4/5-u+τ ≤ -b+max 0 (l+w-Y)+n+max 0 (4/5-w)) :
    l = W ∧ w = W ∧ n = 2/5-u ∧ b = 0 ∧ τ = 0 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  rcases le_total 0 (l+w-Y) with h₁|h₁ <;>
    rcases le_total 0 (4/5-w) with h₂|h₂
  all_goals first | rw [max_eq_right h₁] at edges | rw [max_eq_left h₁] at edges
  all_goals first | rw [max_eq_right h₂] at edges | rw [max_eq_left h₂] at edges
  all_goals refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- The row has n representatives and P labels at each representative.
The second-moment estimate for the same complementary polynomial is decisive. -/
theorem no_thinning {n P u σ v cells : ℝ} (hu : 0 < u) (hn : n = 2/5-u)
    (nlab : P = 2/5-v) (lo : 0 ≤ v) (amp : v ≤ σ)
    (cs : 2*(n+P) ≤ cells + max (n+P) (2*n))
    (grid : cells ≤ n+2/5-2*σ) : v = 0 ∧ σ = 0 := by
  rcases le_total (n+P) (2*n) with h|h
  · rw [max_eq_right h] at cs
    exfalso; linarith
  · rw [max_eq_left h] at cs
    constructor <;> linarith

theorem graph_reduction {t u g Y W e π ξ H z L : ℝ} (h : Arc t u g Y W)
    (he : 0 ≤ e) (hp : 0 ≤ π) (hi : 0 ≤ ξ)
    (zero : L ≤ max 0 (W-u+2/5-(Y-2/5)))
    (deg : H = 2*(u-e)-3*π-ξ+L)
    (range : z ≤ W-3*u+e+2*π+ξ+2*H) :
    H ≤ u+t/2 ∧ z ≤ 6/5+t/2-u ∧ H < 2/5 ∧
    2*(u-e)-2*π-ξ+L < 2/5 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  rcases le_max_iff.mp zero with hz|hz <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem graph_margins {t u g Y W z H r : ℝ} (h : Arc t u g Y W)
    (hr : 1-u ≤ r) (hd : H ≤ u+t/2) (hz : z ≤ 6/5+t/2-u) :
    z < Y-2/5 ∧ z+t < 17/10 ∧ z-W < 2/5 ∧ 2*H < g ∧
    2*H+max (2*z-Y-2/5) (z-r+t) < g+2/5 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  rcases le_total (2*z-Y-2/5) (z-r+t) with hh|hh
  · rw [max_eq_right hh]; linarith
  · rw [max_eq_left hh]; linarith

theorem rotation_impossible {t u g Y W z H w : ℝ} (h : Arc t u g Y W)
    (hd : H ≤ u+t/2) (hz : z ≤ 6/5+t/2-u) (low : W ≤ w) (high : w ≤ z) :
    2*H-g+z-w+2*max 0 (2*w-Y-4/5) < 0 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  rcases le_total 0 (2*w-Y-4/5) with hh|hh
  · rw [max_eq_right hh]; linarith
  · rw [max_eq_left hh]; linarith

theorem old_vertex :
    ¬ (2*((12/35:ℝ)+12/35) ≤ (22/35)+max (12/35+12/35) (2*(12/35))) := by
  norm_num

#print axioms one_edge
#print axioms first_pairs
#print axioms row_saturation
#print axioms no_thinning
#print axioms graph_reduction
#print axioms graph_margins
#print axioms rotation_impossible
#print axioms old_vertex
end PrimeDilation
