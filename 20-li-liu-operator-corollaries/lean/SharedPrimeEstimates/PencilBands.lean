module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- Loss of the full-rank term after the layer constraint. -/
theorem full_rank_cost {x u t d p s : ℝ}
    (hp : 2*p ≤ 1+x) (hu : 0 ≤ u)
    (hd : d ≤ t) (layer : x+u+t-d ≤ 1/3+s) :
    2*(2-p)+3*p-2+t-(d+3-x) ≤ 3*s/2 := by linarith

theorem principal_band {x u t d p s : ℝ}
    (hu : 0 ≤ u) (hp : 2*p ≤ 1+x) (hl : 2/3-s+u ≤ p)
    (hd : d ≤ t) (layer : x+u+t-d ≤ 1/3+s) :
    u ≤ s ∧ 1/3-2*s ≤ x ∧ t-d ≤ 3*s := by
  constructor
  · linarith
  constructor <;> linarith

theorem dual_gap {t d p s w n : ℝ}
    (hs : s ≤ 4/3435) (ht : 217/1000 ≤ t)
    (hp : 2/3-s ≤ p) (hw : w=2-p-t+68/1000)
    (hn : 4/3-t-3*s ≤ n) (hd : 2/3-s ≤ d) :
    max (2*w-(2-t)) (w-d)+(w-d)+3*s/2 < n := by
  rcases max_choice (2*w-(2-t)) (w-d) with e|e <;> rw [e] <;> linarith

/-- A second derivative estimate on any truncated interval. -/
theorem derivative_saving {low high v : ℝ} (h : low ≤ v) (k : v ≤ high) :
    min (low/2) (67/1000-high/2) ≤ min (v/2) (67/1000-v/2) := by
  apply min_le_min <;> linarith

theorem pencil_lower {v : ℝ} (a : 3/100 ≤ v) (b : v ≤ 11/100) :
    (1 : ℝ)/400 ≤ min (v/2) (67/1000-v/2) := by
  apply le_min <;> linarith

theorem pencil_middle {v : ℝ} (a : 11/100 ≤ v) (b : v ≤ 16/100) :
    let u := v-67/1000+1/100
    2*((1 : ℝ)/400) ≤ min (1/100) (min (u/2) (67/1000-u/2)) := by
  dsimp
  exact le_min (by norm_num) (le_min (by linarith) (by linarith))

theorem pencil_upper {v : ℝ} (a : 16/100 ≤ v) (b : v ≤ 223/1000) :
    let u := v-2*(67/1000)+5/1000+1/100
    4*((1 : ℝ)/400) ≤ min (1/100) (min (u/2) (67/1000-u/2)) := by
  dsimp
  exact le_min (by norm_num) (le_min (by linarith) (by linarith))

theorem twist_room {s : ℝ} (hs : s ≤ 4/3435) :
    s < 1/750 ∧ 3*s/2 < 1/400 := by constructor <;> linarith

#print axioms full_rank_cost
#print axioms principal_band
#print axioms dual_gap
#print axioms derivative_saving
#print axioms pencil_lower
#print axioms pencil_middle
#print axioms pencil_upper
#print axioms twist_room

end SharedPrimeEstimates
