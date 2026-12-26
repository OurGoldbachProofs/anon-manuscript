module
public import DoubledFrequencies
public import PackedWindows
public import PairedChains

@[expose] public section
namespace CoupledArcBounds

theorem high_centers {c s b e n : ℝ} (mass : c+s ≤ b+n)
    (deg : e ≤ s) (subset : c ≤ n) : c ≤ n-max 0 (e-b) := by
  rcases max_choice 0 (e-b) with a|a <;> rw [a] <;> linarith

theorem rotated_budget {A b H z Z ν ρ d e c n g : ℝ}
    (cost : ρ = 2*ν-A-b) (good : 2*b-H ≤ d)
    (degree : d ≤ ρ+e)
    (centers : c ≤ n-max 0 (e-b))
    (bound : n ≤ ν-g)
    (rotate : 2*d ≤ 2*ρ+c+2*(4*b-ν)-(4*b-z))
    (height : ν ≤ z) (endpoint : z ≤ Z) :
    g+max 0 (b-H-(2*Z-A-b)) ≤ 2*H+4*Z-2*A-2*b := by
  have le : max 0 (b-H-(2*Z-A-b)) ≤ max 0 (e-b) :=
    max_le_max le_rfl (by linarith)
  linarith

theorem below_split {j t θ β m : ℝ}
    (triv : m ≤ 1) (mass : m+3*j ≤ β+1-θ+t/2-j) :
    m+j ≤ 1+(β-θ+t/2)/4 := by linarith

theorem above_split {j θ β m : ℝ}
    (triv : m ≤ 1) (mass : m+3*j ≤ β+1-θ) :
    m+j ≤ 1+(β-θ)/3 := by linarith

theorem spectral_gain :
    let t : ℝ := 2/9-1/5000
    let θ : ℝ := 2/3+1/60000
    let T := 1+max ((1-θ+t/2)/4) ((1-θ)/3)
    T=10/9-1/180000 ∧ 39/35-T=4007/1260000 := by
  dsimp
  norm_num

theorem endpoint_witness :
    let A : ℝ := 108
    let b : ℝ := 18
    let z : ℝ := 68
    let H : ℝ := 8
    b-H-(2*z-A-b)=0 ∧ 2*H+4*z-2*A-2*b=36 := by
  dsimp
  norm_num

#print axioms high_centers
#print axioms rotated_budget
#print axioms below_split
#print axioms above_split
#print axioms spectral_gain
#print axioms endpoint_witness

end CoupledArcBounds
