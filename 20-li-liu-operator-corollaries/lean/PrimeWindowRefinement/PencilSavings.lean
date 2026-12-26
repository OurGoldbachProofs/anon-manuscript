module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- Exact exponent costs on and near the full lattice face. -/
theorem forced_flat {x u t d p F : ℝ}
    (hu : 0 ≤ u) (hd : d ≤ t) (defn : F=x+u+t-d)
    (small : F ≤ 1/3+1/10000000)
    (shorter : 1-F+u ≤ p) (longer : p ≤ (1+x)/2) :
    p ≥ 2/3-1/10000000 ∧ p ≤ 2/3+1/20000000 ∧
    u ≤ 1/10000000 ∧ t-d ≤ 3/10000000 ∧ x ≥ 1/3-2/10000000 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem coarse_pencil_contradiction {x u t d p k : ℝ}
    (hu : 0 ≤ u) (upper : p ≤ (1+x)/2)
    (face : x+u+t-d ≤ 1/3+1/10000000)
    (density : d ≤ t)
    (box : k ≤ 3*p-2+t-1/10000)
    (lower : d+3-x ≤ 2*(2-p)+k) : False := by linarith

theorem dual_mesh {t p w : ℝ} (ht : 4/15 ≤ t) (hp : 2/3-1/10000000 ≤ p)
    (hw : w=2-p-t+2/25) :
    w+t < 17/10 ∧ 3*w-2+t-2/3 < 4/3-t-1/1000 := by
  constructor <;> linarith

theorem thin_partners {x u t d p w n g : ℝ}
    (ht : 4/15 ≤ t) (hd : d ≤ t)
    (hs : x+u+t-d ≤ 1/3+1/10000000)
    (hp : 2/3-1/10000000 ≤ p)
    (hw : w=2-p-t+2/25)
    (nn : n=1+x-u-d) (hh : g=1-x+d-t)
    (amp : x ≥ 1/3-2/10000000) :
    max (2*w-2+t) (w-g) + w-g < n-1/100 := by
  rcases max_choice (2*w-2+t) (w-g) with h|h <;> rw [h] <;> linarith

theorem saturated_volume {x u t d p : ℝ}
    (hu : 0 ≤ u) (hd : d ≤ t)
    (hs : x+u+t-d ≤ 1/3+1/10000000)
    (hp : p ≤ (1+x)/2) :
    2*(2-p)+(3*p-2+t) - (d+3-x) < 1/1000000 := by linarith

theorem below_half_gap {t F : ℝ} (ht : 4/15 + 1/100000 ≤ t)
    (hs : F ≤ 1/3+1/10000000) :
    2*F-t < 2/5 ∧ 3*F < 1+t ∧ 3*(2*F-t)/2 < 1-F := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem six_equal {a b c d e f g : ℝ} (tot : a+b+c+d+e+f ≤ 2)
    (s : a ≤ b) (h : b ≤ c) (i : b ≤ d) (j : b ≤ e) (k : b ≤ f)
    (p : g ≤ a+b) (hg : 2/3-1/10000000 ≤ g) :
    g ≤ 2/3 ∧ 333/1000 < b ∧ b < 334/1000 ∧ a > 33/100 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem degree_cut {a x u r σ : ℝ}
    (hu : 0 ≤ u) (s : 1/3-2/100000 ≤ a) (b : a ≤ x)
    (f : x+u ≤ 1/3+1/100000) (hr : r ≤ 1)
    (cd : σ ≤ x-a+u+r-1+max (3*a-r) 0) : σ ≤ 8/100000 := by
  rcases max_choice (3*a-r) 0 with h|h <;> rw [h] at cd <;> linarith

theorem mixed_energy {F cost : ℝ}
    (hs : 1/3+1/10000000 ≤ F)
    (hc : 2*cost ≤ 5-F) : cost ≤ 7/3-1/20000000 := by linarith

theorem rank_edge {t : ℝ} :
    let a := (2:ℝ)/5
    let y := 2-t
    let n := 4/3-t
    let H := 2*a-2/3
    let z := n+2*H
    z = y+a-2*a ∧ 2*(2*a-H)-n=6*a-(y+a) := by
  dsimp
  constructor <;> ring

theorem unweighted_barrier (u : ℝ) (hu : 0 ≤ u) :
    min (1+1/9) (1+1/3-2*(1/9):ℝ) = 10/9 ∧
    1+1/3-2*(1/9+u) ≤ 10/9 := by
  constructor
  · apply le_antisymm
    · exact le_trans (min_le_left _ _) (by linarith)
    · apply le_min <;> linarith
  · linarith

#print axioms forced_flat
#print axioms coarse_pencil_contradiction
#print axioms dual_mesh
#print axioms thin_partners
#print axioms saturated_volume
#print axioms below_half_gap
#print axioms six_equal
#print axioms degree_cut
#print axioms mixed_energy
#print axioms rank_edge
#print axioms unweighted_barrier

end PrimeWindowRefinement
